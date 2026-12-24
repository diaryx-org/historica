//! Lanes for a revision graph, drawn one row per revision.
//!
//! The rows arrive newest first with every child above its parents. Walking
//! down them, each lane holds the revision it is waiting to reach; a revision
//! takes the lane that waited for it (or a free one), its first parent
//! continues that lane, and its other parents open lanes of their own. Lanes
//! that waited for the same revision close into it.
//!
//! `web/src/graph.ts` is the same layout, for the page that draws a graph
//! without asking this library. Both are tested against `tests/lanes.json`.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

/// One line between a row and the row below it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct Edge {
    /// The lane it leaves this row from.
    pub from: usize,
    /// The lane it reaches the next row in.
    pub to: usize,
    /// The lane whose colour it takes.
    pub lane: usize,
}

/// Where a graph's rows and lines are drawn.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Lanes {
    /// The lane each row's node sits in.
    pub columns: Vec<usize>,
    /// The lines below each row.
    pub edges: Vec<Vec<Edge>>,
    /// The most lanes open at once.
    pub width: usize,
}

impl Lanes {
    /// Lay out `rows`, each a revision and its parents.
    pub fn of(rows: &[(&str, &[String])]) -> Self {
        let present: BTreeSet<&str> = rows.iter().map(|(id, _)| *id).collect();
        let mut lanes: Vec<Option<&str>> = Vec::new();
        let mut columns = Vec::with_capacity(rows.len());
        let mut below: Vec<Vec<(usize, &str, bool)>> = Vec::with_capacity(rows.len());
        let mut width = 0;

        for (id, parents) in rows {
            let column = match lanes.iter().position(|lane| *lane == Some(id)) {
                Some(column) => column,
                None => free(&mut lanes),
            };
            // Every lane that waited for this revision closes here.
            for lane in lanes.iter_mut().filter(|lane| **lane == Some(id)) {
                *lane = None;
            }
            columns.push(column);

            // Lanes the node opens or continues, and ones it joins, whose own
            // line passes the row as well.
            let mut from_node = BTreeSet::new();
            let mut joined = BTreeSet::new();
            // Parents the store does not hold have nothing to draw a line to.
            for (at, parent) in parents.iter().map(String::as_str).enumerate() {
                if !present.contains(parent) {
                    continue;
                }
                // A lane already waits for it: join that lane rather than
                // open another.
                if let Some(lane) = lanes.iter().position(|lane| *lane == Some(parent)) {
                    if !from_node.contains(&lane) {
                        joined.insert(lane);
                    }
                    continue;
                }
                let lane = match at == 0 && lanes[column].is_none() {
                    true => column,
                    false => free(&mut lanes),
                };
                lanes[lane] = Some(parent);
                from_node.insert(lane);
            }
            while lanes.last() == Some(&None) {
                lanes.pop();
            }
            width = width.max(lanes.len()).max(column + 1);
            below.push(
                lanes
                    .iter()
                    .enumerate()
                    .filter_map(|(lane, id)| Some((lane, (*id)?)))
                    .flat_map(|(lane, id)| {
                        let through = (!from_node.contains(&lane)).then_some((lane, id, false));
                        let node = from_node.contains(&lane) || joined.contains(&lane);
                        through.into_iter().chain(node.then_some((lane, id, true)))
                    })
                    .collect(),
            );
        }

        let edges = below
            .iter()
            .enumerate()
            .map(|(row, open)| {
                open.iter()
                    .map(|(lane, id, from_node)| Edge {
                        from: if *from_node { columns[row] } else { *lane },
                        to: match rows.get(row + 1) {
                            Some((next, _)) if next == id => columns[row + 1],
                            _ => *lane,
                        },
                        lane: *lane,
                    })
                    .collect()
            })
            .collect();
        Self {
            columns,
            edges,
            width,
        }
    }

    /// The layout of some of its rows, each in the lane the whole gave it.
    pub fn part(&self, rows: std::ops::Range<usize>) -> Self {
        let columns = self.columns[rows.clone()].to_vec();
        let edges = self.edges[rows].to_vec();
        let width = columns
            .iter()
            .copied()
            .chain(edges.iter().flatten().flat_map(|edge| [edge.from, edge.to]))
            .max()
            .map_or(0, |widest| widest + 1);
        Self {
            columns,
            edges,
            width,
        }
    }
}

/// The first lane nothing waits in, opened at the end where there is none.
fn free(lanes: &mut Vec<Option<&str>>) -> usize {
    match lanes.iter().position(Option::is_none) {
        Some(lane) => lane,
        None => {
            lanes.push(None);
            lanes.len() - 1
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn edge(from: usize, to: usize, lane: usize) -> Edge {
        Edge { from, to, lane }
    }

    /// `web/test/graph.test.mjs` holds `web/src/graph.ts` to the same file.
    #[test]
    fn the_page_and_this_lay_a_graph_out_alike() {
        #[derive(Deserialize)]
        struct Row {
            id: String,
            parents: Vec<String>,
        }
        #[derive(Deserialize)]
        struct Case {
            name: String,
            rows: Vec<Row>,
            lanes: Lanes,
        }
        let cases: Vec<Case> = serde_json::from_str(include_str!("../tests/lanes.json")).unwrap();
        assert!(!cases.is_empty());
        for Case { name, rows, lanes } in cases {
            let rows: Vec<(&str, &[String])> = rows
                .iter()
                .map(|row| (row.id.as_str(), row.parents.as_slice()))
                .collect();
            assert_eq!(Lanes::of(&rows), lanes, "{name}");
        }
    }

    #[test]
    fn a_line_stays_in_one_lane() {
        let (b, a) = (["b".to_owned()], ["a".to_owned()]);
        let lanes = Lanes::of(&[("c", &b), ("b", &a), ("a", &[])]);
        assert_eq!(lanes.columns, [0, 0, 0]);
        assert_eq!(
            lanes.edges,
            [vec![edge(0, 0, 0)], vec![edge(0, 0, 0)], vec![]]
        );
        assert_eq!(lanes.width, 1);
    }

    #[test]
    fn a_merge_opens_a_lane_and_the_fork_closes_it() {
        let merged = ["left".to_owned(), "right".to_owned()];
        let base = ["base".to_owned()];
        let lanes = Lanes::of(&[
            ("merge", &merged),
            ("left", &base),
            ("right", &base),
            ("base", &[]),
        ]);
        assert_eq!(lanes.columns, [0, 0, 1, 0]);
        assert_eq!(lanes.edges[0], [edge(0, 0, 0), edge(0, 1, 1)]);
        assert_eq!(lanes.edges[1], [edge(0, 0, 0), edge(1, 1, 1)]);
        // `right` joins the lane already waiting for `base`, beside the line
        // that waited in it.
        assert_eq!(lanes.edges[2], [edge(0, 0, 0), edge(1, 0, 0)]);
        assert_eq!(lanes.width, 2);

        let last = lanes.part(2..4);
        assert_eq!(last.columns, [1, 0]);
        assert_eq!(last.width, 2);
    }

    #[test]
    fn a_parent_the_store_lacks_is_drawn_to_by_nothing() {
        let gone = ["gone".to_owned()];
        let lanes = Lanes::of(&[("only", &gone)]);
        assert_eq!(lanes.edges, [vec![]]);
        assert_eq!(lanes.width, 1);
    }
}

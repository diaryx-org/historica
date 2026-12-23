//! The revision graph in characters, for a terminal.
//!
//! A lane is two cells wide. A revision is a row, its node a dot among the
//! lanes that pass it; where a line changes lane on its way to the next row,
//! a row of corners goes between.

use historica_view::lanes::Lanes;

/// A run of characters, and the lane whose colour they take.
pub(crate) type Run = (String, usize);

const UP: u8 = 1;
const DOWN: u8 = 2;
const LEFT: u8 = 4;
const RIGHT: u8 = 8;

/// The characters of each row, and of the row of corners under it where
/// there is one. `hollow` is whether a row's node is drawn empty.
pub(crate) fn rows(
    lanes: &Lanes,
    hollow: impl Fn(usize) -> bool,
) -> Vec<(Vec<Run>, Option<Vec<Run>>)> {
    let width = lanes.width.max(1);
    (0..lanes.columns.len())
        .map(|row| {
            let column = lanes.columns[row];
            let below = &lanes.edges[row];
            let above = row.checked_sub(1).map(|row| &lanes.edges[row]);
            let mut node = vec![(0, 0); width];
            for edge in below.iter().filter(|edge| edge.from != column) {
                node[edge.from] = (UP | DOWN, edge.lane);
            }
            for edge in above.into_iter().flatten().filter(|e| e.to != column) {
                node[edge.to] = (UP | DOWN, edge.lane);
            }
            let mut drawn = draw(&node, column + 1);
            drawn[column] = (if hollow(row) { "○ " } else { "● " }.to_owned(), column);

            // The last row's lines lead to the next part.
            let bent = row + 1 < lanes.columns.len() && below.iter().any(|e| e.from != e.to);
            let corners = bent.then(|| {
                let mut cells = vec![(0, 0); width];
                let mut join = |at: usize, sides: u8, lane: usize| {
                    if cells[at].0 == 0 {
                        cells[at].1 = lane;
                    }
                    cells[at].0 |= sides;
                };
                for edge in below {
                    let (from, to) = (edge.from, edge.to);
                    if from == to {
                        join(from, UP | DOWN, edge.lane);
                        continue;
                    }
                    let (out, into) = match from < to {
                        true => (RIGHT, LEFT),
                        false => (LEFT, RIGHT),
                    };
                    join(from, UP | out, edge.lane);
                    join(to, DOWN | into, edge.lane);
                    for between in from.min(to) + 1..from.max(to) {
                        join(between, LEFT | RIGHT, edge.lane);
                    }
                }
                draw(&cells, 0)
            });
            (drawn, corners)
        })
        .collect()
}

/// Each lane's two cells: where its lines go, and the line to the next. The
/// lanes past the last one drawn are left off, as a row's title starts there.
fn draw(cells: &[(u8, usize)], least: usize) -> Vec<Run> {
    let last = cells
        .iter()
        .rposition(|cell| cell.0 != 0)
        .map_or(0, |at| at + 1);
    cells[..last.max(least)]
        .iter()
        .map(|&(sides, lane)| {
            let mut text = String::from(glyph(sides));
            text.push(if sides & RIGHT != 0 { '─' } else { ' ' });
            (text, lane)
        })
        .collect()
}

fn glyph(sides: u8) -> char {
    const ALL: [char; 16] = [
        ' ', '╵', '╷', '│', '╴', '╯', '╮', '┤', '╶', '╰', '╭', '├', '─', '┴', '┬', '┼',
    ];
    ALL[usize::from(sides & 15)]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn drawn(rows_: &[(&str, &[&str])]) -> Vec<String> {
        let owned: Vec<(&str, Vec<String>)> = rows_
            .iter()
            .map(|(id, parents)| (*id, parents.iter().map(|p| (*p).to_owned()).collect()))
            .collect();
        let borrowed: Vec<(&str, &[String])> =
            owned.iter().map(|(id, p)| (*id, p.as_slice())).collect();
        let text = |runs: Vec<Run>| -> String {
            let line: String = runs.into_iter().map(|(text, _)| text).collect();
            line.trim_end().to_owned()
        };
        rows(&Lanes::of(&borrowed), |_| false)
            .into_iter()
            .flat_map(|(node, corners)| std::iter::once(text(node)).chain(corners.map(text)))
            .collect()
    }

    #[test]
    fn a_line_of_revisions_is_dots() {
        assert_eq!(drawn(&[("b", &["a"]), ("a", &[])]), ["●", "●"]);
    }

    #[test]
    fn a_fork_and_its_merge_open_and_close_a_lane() {
        assert_eq!(
            drawn(&[("m", &["x", "y"]), ("x", &["r"]), ("y", &["r"]), ("r", &[]),]),
            ["●", "├─╮", "● │", "│ ●", "├─╯", "●"]
        );
    }
}

//! The pages, rendered as the worker renders them.

use dioxus::prelude::*;
use historica_hub_app::{
    App, Content, Key, Listed, Me, Overview, Page, Repo, embedded, stylesheet, stylesheet_version,
};
use historica_view::lanes::{Edge, Lanes};
use historica_view::pages::{
    Body, Changes, Did, Entry, Face, FilePage, FilesPage, FolderPage, HistoryPage, RevisionPage,
    Timeline,
};
use historica_view::workspace::Readme;

fn render(page: Page) -> String {
    let mut dom = VirtualDom::new(App).with_root_context(page);
    dom.rebuild_in_place();
    dioxus_ssr::render(&dom)
}

fn repo() -> Repo {
    Repo {
        owner: "ada".into(),
        slug: "historica".into(),
        private: false,
        forked_from: None,
        origin: "https://hub.example.org".into(),
        signed_in: false,
        mine: false,
        folder: None,
    }
}

const FRONT: &str = "2686b27369fed20b8cb8999c19396fc6f195ce36d68048848a7432ec61ffaa46";

fn entry(id: &str, title: &str) -> Entry {
    Entry {
        id: id.into(),
        title: title.into(),
        author: "Ada Lovelace".into(),
        when: "2026-10-16T18:00:00Z".into(),
        names: Vec::new(),
        head: false,
        superseded: false,
        divergent: false,
    }
}

fn about(repo: Repo, shown: Content) -> Page {
    Page::Repository { repo, shown }
}

fn front(overview: Overview) -> Content {
    Content::Overview {
        overview,
        front: entry(FRONT, "Describe the hub"),
        revisions: 3,
    }
}

#[test]
fn home_lists_the_repositories() {
    let html = render(Page::Home {
        repositories: vec![
            Listed {
                owner: "ada".into(),
                slug: "historica".into(),
            },
            Listed {
                owner: "grace".into(),
                slug: "historica".into(),
            },
        ],
    });
    assert!(html.contains(r#"href="/ada/historica""#), "{html}");
    assert!(html.contains(r#"href="/grace/historica""#), "{html}");
}

#[test]
fn an_overview_has_the_readme_and_both_copy_commands() {
    let html = render(about(
        repo(),
        front(Overview {
            title: Some("Historica".into()),
            description: Some("Readable version control".into()),
            readme: Some(Readme {
                file: "f".into(),
                path: "README.md".into(),
                html: "<h1>Historica</h1><p>The readable files are the authority.</p>".into(),
            }),
        }),
    ));
    assert!(
        html.contains("<h1>Historica</h1>"),
        "the README goes in as HTML: {html}"
    );
    assert!(html.contains("historica fetch https://hub.example.org/ada/historica/offer.txt"));
    assert!(html.contains("git clone https://hub.example.org/ada/historica.git"));
    assert!(
        html.contains(&format!(r#"href="/ada/historica/history/{FRONT}""#)),
        "{html}"
    );
    assert!(!html.contains("Private"), "{html}");
    assert!(html.contains("3 revisions"), "{html}");
    assert!(html.contains("2686b27369"), "{html}");
}

#[test]
fn page_data_cannot_close_its_script_element() {
    let page = Page::Missing {
        why: "</script><script>alert(1)</script>".into(),
    };
    let data = embedded(&page);
    assert!(!data.contains("</script>"), "{data}");
    let back: Page = serde_json::from_str(&data).expect("still JSON");
    assert_eq!(back, page);
}

#[test]
fn a_private_fork_says_so_and_links_its_parent() {
    let html = render(about(
        Repo {
            owner: "grace".into(),
            private: true,
            forked_from: Some("ada/historica".into()),
            ..repo()
        },
        front(Overview {
            title: None,
            description: None,
            readme: None,
        }),
    ));
    assert!(html.contains("Private"), "{html}");
    assert!(html.contains(r#"href="/ada/historica""#), "{html}");
    assert!(html.contains("git clone https://hub.example.org/grace/historica.git"));
}

#[test]
fn every_page_is_unit_s_without_the_stylesheet_inline() {
    let html = render(Page::Missing { why: "x".into() });
    assert!(html.contains("unit-root hub"), "{html}");
    assert!(!html.contains("<style"), "{html}");
    // The served stylesheet has unit's theme and the hub's own.
    assert!(stylesheet().contains("--unit-accent"));
    assert!(stylesheet().contains(".hub-header"));
    assert_eq!(stylesheet_version().len(), 16);
}

fn account(me: Option<Me>, reset: Option<String>) -> Page {
    Page::Account {
        me,
        origin: "https://hub.example.org".into(),
        reset,
        problem: None,
    }
}

#[test]
fn signed_out_the_account_page_asks_for_a_password_a_manager_can_fill() {
    let html = render(account(None, None));
    assert!(html.contains("Sign in"), "{html}");
    assert!(html.contains("Create account"), "{html}");
    assert!(
        html.contains(r#"autocomplete="current-password""#),
        "{html}"
    );
    assert!(html.contains(r#"type="email""#), "{html}");
    assert!(!html.contains("Push keys"), "{html}");
}

#[test]
fn signed_in_the_account_page_lists_the_keys_and_never_a_key() {
    let html = render(account(
        Some(Me {
            email: "ada@example.org".into(),
            handle: Some("ada".into()),
            keys: vec![Key {
                id: "k1".into(),
                name: Some("laptop".into()),
                start: Some("hub_ab".into()),
            }],
        }),
        None,
    ));
    assert!(html.contains("Signed in as ada@example.org."), "{html}");
    assert!(html.contains("/ada/&#60;name&#62;"), "{html}");
    assert!(html.contains("laptop"), "{html}");
    assert!(html.contains("hub_ab…"), "{html}");
    assert!(html.contains("Make a push key"), "{html}");
}

#[test]
fn a_reset_link_asks_for_the_new_password_alone() {
    let html = render(account(None, Some("t0ken".into())));
    assert!(html.contains("Choose a new password"), "{html}");
    assert!(html.contains(r#"autocomplete="new-password""#), "{html}");
    assert!(!html.contains("Create account"), "{html}");
}

#[test]
fn only_an_owner_is_shown_the_settings_and_only_others_a_fork() {
    let nothing = || {
        front(Overview {
            title: None,
            description: None,
            readme: None,
        })
    };
    let settings = r#"href="/ada/historica/settings""#;
    let stranger = render(about(repo(), nothing()));
    assert!(!stranger.contains(settings), "{stranger}");
    assert!(stranger.contains("Sign in to fork it"), "{stranger}");
    let signed_in = render(about(
        Repo {
            signed_in: true,
            ..repo()
        },
        nothing(),
    ));
    assert!(signed_in.contains(">Fork<"), "{signed_in}");
    assert!(!signed_in.contains(settings), "{signed_in}");
    let owner = render(about(
        Repo {
            signed_in: true,
            mine: true,
            ..repo()
        },
        nothing(),
    ));
    assert!(owner.contains(settings), "{owner}");
    assert!(!owner.contains(">Fork<"), "{owner}");
}

#[test]
fn the_history_draws_a_row_and_a_node_for_each_revision() {
    let page = HistoryPage {
        revisions: vec![
            entry(FRONT, "Newest <first>"),
            entry(&"a".repeat(64), "Begin"),
        ],
        lanes: Lanes {
            columns: vec![0, 0],
            edges: vec![
                vec![Edge {
                    from: 0,
                    to: 0,
                    lane: 0,
                }],
                vec![],
            ],
            width: 1,
        },
        part: 2,
        parts: 3,
        total: 202,
    };
    let html = render(about(repo(), Content::History(page)));
    assert_eq!(html.matches("<circle").count(), 2, "{html}");
    assert_eq!(html.matches("<path").count(), 1, "{html}");
    assert!(html.contains("Newest &#60;first&#62;"), "{html}");
    assert!(html.contains(r#"href="/ada/historica/history""#), "{html}");
    assert!(html.contains("/ada/historica/history?part=3"), "{html}");
    assert!(html.contains("202 revisions"), "{html}");
}

#[test]
fn a_file_s_lines_are_text_and_never_markup() {
    let page = FilePage {
        at: entry(FRONT, "Newest"),
        latest: false,
        file: "kxryz".into(),
        path: "src/<b>.html".into(),
        shown: None,
        timeline: Timeline {
            versions: Vec::new(),
            total: 0,
        },
        older: None,
        newer: None,
        face: Face::Content,
        faces: vec![Face::Content, Face::Blame],
        body: Body::Lines {
            lines: vec!["<script>alert(1)</script>".into()],
            cut: Some(9),
        },
    };
    let html = render(about(repo(), Content::Files(FilesPage::File(page))));
    assert!(!html.contains("<script>"), "{html}");
    assert!(html.contains("The first 1 of 9 lines."), "{html}");
    // A moment the reader chose is kept as they go up the path, and the way
    // back to the front has none.
    assert!(
        html.contains(&format!(r#"href="/ada/historica/files/{FRONT}?path=src""#)),
        "{html}"
    );
    assert!(
        html.contains(r#"href="/ada/historica/files?file=kxryz""#),
        "{html}"
    );
}

#[test]
fn a_folder_at_the_front_links_without_a_moment() {
    let page = FolderPage {
        at: entry(FRONT, "Newest"),
        latest: true,
        path: "docs".into(),
        folders: vec!["a & b".into()],
        files: Vec::new(),
        timeline: Timeline {
            versions: Vec::new(),
            total: 0,
        },
    };
    let html = render(about(repo(), Content::Files(FilesPage::Folder(page))));
    assert!(
        html.contains("/ada/historica/files?path=docs/a%20%26%20b"),
        "{html}"
    );
}

#[test]
fn a_comparison_too_long_to_show_says_so() {
    use historica_view::view::FileChange;
    let page = RevisionPage {
        entry: entry(FRONT, "Vendor it all"),
        change: "kx".into(),
        author: "Ada Lovelace <ada@example.com>".into(),
        body: String::new(),
        parents: Vec::new(),
        supersedes: Vec::new(),
        proposals: vec![("change-sets/kx".into(), "Vendoring".into())],
        did: Did::Changes(Changes {
            against: None,
            files: vec![FileChange {
                file: "f".into(),
                from: None,
                to: Some("big.txt".into()),
                kind: "added".into(),
                hunks: Some(Vec::new()),
                mode: None,
            }],
            cut: ["f".to_owned()].into(),
        }),
    };
    let html = render(about(repo(), Content::Revision(page)));
    assert!(html.contains("Too long to show here"), "{html}");
    assert!(
        html.contains("/ada/historica/proposals?name=change-sets/kx"),
        "{html}"
    );
}

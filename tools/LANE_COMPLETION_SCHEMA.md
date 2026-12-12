# Standard Research-Lane Completion Record & Research Leverage Rubric

Every research, discovery, sparring, or audit lane should end its final handback with this compact 8-field YAML block (alongside its prose summary and strict List B / List A sections):

```yaml
completion_record:
  proved: "<strongest new unconditional or conditional theorem(s), with exact quantifiers>"
  open_assumptions: "<unproved premises or residual gaps separating this from a universal closure>"
  refuted: "<conjectures, mechanisms, or repair classes explicitly disproved>"
  gate_c_delta: "0/6 (or exact anchor movement against STRENGTH_LEDGER.md)"
  research_leverage: "VERY_HIGH | HIGH | MEDIUM | LOW — <1-line reason>"
  audit_needed: "<specific sections/lemmas requiring independent cross-family review, or none>"
  next_attack: "<single highest-leverage follow-up test or pivot>"
  deliverables_sha256:
    report: "<path> <sha256>"
    verifier: "<path> <sha256>"
    inbox: "<path> <sha256>"
```

## Research Leverage Rubric (Strictly Separate from Gate C)

Gate C measures only actual closure of the six universal anchors (`ABC`, `AXD`, `ERH`, `ARTIN`, `DED`, `GEOM`) in `STRENGTH_LEDGER.md`. **Research Leverage** measures whether a result materially changes the mathematical problem space, even when `gate_c_delta = 0/6`:

| Rating | Criteria |
|---|---|
| `VERY_HIGH` | Closes a universal anchor or an unconditional global component of one. |
| `HIGH` | Proved bridge changing the problem class (e.g. moving family $\to$ single fixed low-genus receiver); architecture-killing counterexample eliminating an entire natural repair class; or a decisive benchmark separating competing explanations. |
| `MEDIUM` | Sharp new equivalence with clear methodological leverage, substantive verified audit uncovering key qualifications/bugs, or tight quantitative improvement opening a concrete new attack regime. |
| `LOW` | Additional special cases of an already settled local theory, redundant reformulations without leverage, or Lean declarations adding no new mathematical content. |

## Event-Driven Fresh-Context Scientific Coach Triggers (Non-Blocking)

A fresh-context, high-reasoning Coach session (rotating across model families, never a mandatory dispatch approval gate, and invited to prove new lemmas or counterexamples directly) should be triggered on:
1. New `HIGH` / `VERY_HIGH` P0 theorem (hunt immediate consequences & missed applications).
2. Refutation of a P0 candidate (identify weakest surviving variant).
3. Two consecutive stalled sparring rounds on a flagship lane (challenge the overall architecture).
4. Cross-family mathematical contradiction (isolate the exact disputed lemma).
5. Completion of a major persistent/BIG run (mine and rank surviving leads).
6. Periodic 6–8 hour independent strategic zoom-out.

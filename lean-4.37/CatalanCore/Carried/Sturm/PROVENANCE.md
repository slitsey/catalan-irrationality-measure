# Sturm declaration carry

Source is the pinned Tau Ceti revision
`c30e47e9292789d0adcc1e8e491a42a13bafa15a`. The selection starts at
`TauCeti.Sturm.card_roots_toFinset`, `TauCeti.Sturm.sum_sign` and the checked
remainder interface from `Algebra/Polynomial/Sturm`. Proof and definition
bodies are copied verbatim. Module imports point to this directory, and the
source declarations retain their original names and notices.

The pre-install slice compiled as 27 source modules with 138 declaration
blocks, emitting 222 kernel constants. The summed timed replay of those
modules took 1.3072111 seconds with their imports loaded. The measurement
excludes elaboration and load time. Receipts are
`job.lowner-hp.c15-sturm-pruned2` and `job.lowner-hp.c15-sturm-timed`.
The separate `Root.lean` supplies the public import and records axiom checks.

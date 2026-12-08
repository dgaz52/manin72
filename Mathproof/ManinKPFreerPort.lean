/-
Adapted from Cameron Freer, Hilbert10 v2.3.0, revision
082fc231a330aa44958d7f6ecf384c8971263d84.
https://github.com/cameronfreer/hilbert10

Apache-2.0. Original module notices are retained below.
The dependency closure is combined into one source. A search lemma uses
the current spelling of Nat.mem_rfind, and one private lemma was renamed
to distinguish it from an identically named lemma in another module.
This umbrella module re-exports the three parts into which the combined source was
split to respect a 10,000-line-per-file limit.
-/
module

public import Mathproof.ManinKPFreerPort.Part1
public import Mathproof.ManinKPFreerPort.Part2
public import Mathproof.ManinKPFreerPort.Part3

@[expose] public section

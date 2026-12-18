module

/-
Single module to load the library (port of `theories/all.v`);
like in Rocq, it excludes `Coinduction.Companion` and `Coinduction.Tests`.
-/
public import Coinduction.Lattice
public import Coinduction.Tower
public import Coinduction.Rel
public import Coinduction.Tactics

module

@[expose] public section

/-!
# Core Definitions for Order-204 Five-Way Disjoint Tournament

Identical definitions to `Challenge.lean` (plus `SLO` for the Slater modular collapse proof).
-/

namespace FiveWayDisjoint

structure Tournament (n : Nat) where
  beats : Fin n → Fin n → Bool
  irrefl : ∀ v : Fin n, beats v v = false
  complete_asym : ∀ u v : Fin n, u ≠ v → beats u v = !beats v u

def outDegree {n : Nat} (T : Tournament n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => T.beats v u)).length

def inDegree {n : Nat} (T : Tournament n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => T.beats u v)).length

def InCopeland {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ∀ u : Fin n, outDegree T u ≤ outDegree T v

def Covers {n : Nat} (T : Tournament n) (u v : Fin n) : Prop :=
  T.beats u v = true ∧ ∀ x : Fin n, T.beats v x = true → T.beats u x = true

def InUncovered {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ¬ ∃ u : Fin n, Covers T u v

def IsTransitiveSubset {n : Nat} (T : Tournament n) (S : Fin n → Bool) : Prop :=
  ∀ a b c : Fin n, S a = true → S b = true → S c = true →
    T.beats a b = true → T.beats b c = true → T.beats a c = true

def IsTopOf {n : Nat} (T : Tournament n) (S : Fin n → Bool) (v : Fin n) : Prop :=
  S v = true ∧ ∀ u : Fin n, S u = true → u ≠ v → T.beats v u = true

def IsMaximalTransitive {n : Nat} (T : Tournament n) (S : Fin n → Bool) : Prop :=
  IsTransitiveSubset T S ∧
  ∀ S' : Fin n → Bool, IsTransitiveSubset T S' →
    (∀ x : Fin n, S x = true → S' x = true) →
    (∀ x : Fin n, S' x = true → S x = true)

def InBanks {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ∃ S : Fin n → Bool, IsMaximalTransitive T S ∧ IsTopOf T S v

structure LinearOrder (n : Nat) where
  pos : Fin n → Fin n
  inj : ∀ u v : Fin n, pos u = pos v → u = v

def upsets {n : Nat} (T : Tournament n) (ord : LinearOrder n) : Nat :=
  ((List.finRange n).flatMap fun u =>
    (List.finRange n).filter fun v => decide (ord.pos u < ord.pos v) && T.beats v u).length

def InSlater {n : Nat} (T : Tournament n) (hn : 0 < n) (v : Fin n) : Prop :=
  ∃ ord : LinearOrder n, ord.pos v = ⟨0, hn⟩ ∧
    ∀ ord' : LinearOrder n, upsets T ord ≤ upsets T ord'

def margin {n : Nat} (T : Tournament n) (u v : Fin n) : Int :=
  if T.beats u v then 1 else if T.beats v u then -1 else 0

def payoff {n : Nat} (T : Tournament n) (w : Fin n → Nat) (u : Fin n) : Int :=
  ((List.finRange n).map fun v => margin T u v * Int.ofNat (w v)).sum

def IsNashWeight {n : Nat} (T : Tournament n) (w : Fin n → Nat) : Prop :=
  (∃ u : Fin n, 0 < w u) ∧ ∀ u : Fin n, payoff T w u ≤ 0

def InBipartisan {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ∃ w : Fin n → Nat, IsNashWeight T w ∧ 0 < w v

def markovInflow {n : Nat} (T : Tournament n) (pi : Fin n → Nat) (u : Fin n) : Nat :=
  ((List.finRange n).map fun v => if T.beats u v then pi v else 0).sum

def IsStationary {n : Nat} (T : Tournament n) (pi : Fin n → Nat) : Prop :=
  (∃ u : Fin n, 0 < pi u) ∧ ∀ u : Fin n, markovInflow T pi u = inDegree T u * pi u

def InMarkov {n : Nat} (T : Tournament n) (v : Fin n) : Prop :=
  ∃ pi : Fin n → Nat, IsStationary T pi ∧ ∀ u : Fin n, pi u ≤ pi v

/-- Strict linear order on `Fin n`, represented by its comparison predicate `lt`.
    Used internally for modular Slater collapse. -/
structure SLO (n : Nat) where
  lt : Fin n → Fin n → Bool
  irrefl : ∀ x : Fin n, lt x x = false
  trans : ∀ x y z : Fin n, lt x y = true → lt y z = true → lt x z = true
  total : ∀ x y : Fin n, x ≠ y → lt x y = true ∨ lt y x = true

end FiveWayDisjoint

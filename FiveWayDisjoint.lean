module

public import FiveWayDisjoint.Defs
public import FiveWayDisjoint.Data
public import FiveWayDisjoint.Bipartisan
public import FiveWayDisjoint.CopelandBanks
public import FiveWayDisjoint.SlaterDP
public import FiveWayDisjoint.Slater
public import FiveWayDisjoint.Markov

public section

/-!
# Main Theorem: Order-204 Tournament with Mutually Disjoint Banks, Slater, Copeland, Bipartisan, and Markov Sets

Zero-`sorry`, zero-`native_decide`, zero-Mathlib Lean 4.36.0 proof of
`FiveWayDisjoint.exists_five_way_disjoint_tournament_order_204`.
-/

namespace FiveWayDisjoint

/-- Existence of a strict tournament of order 204 whose Banks, Slater, Copeland,
    Bipartisan, and Markov sets are all nonempty and mutually pairwise disjoint
    (with the Markov set contained in the Uncovered set). -/
theorem exists_five_way_disjoint_tournament_order_204 :
    ∃ T : Tournament 204,
      (∃ v : Fin 204, InBanks T v) ∧
      (∃ v : Fin 204, InSlater T (Nat.zero_lt_succ 203) v) ∧
      (∃ v : Fin 204, InCopeland T v) ∧
      (∃ v : Fin 204, InBipartisan T v) ∧
      (∃ v : Fin 204, InMarkov T v) ∧
      (∀ v : Fin 204, InMarkov T v → InUncovered T v) ∧
      (∀ v : Fin 204, InBanks T v → ¬ InSlater T (Nat.zero_lt_succ 203) v) ∧
      (∀ v : Fin 204, InBanks T v → ¬ InCopeland T v) ∧
      (∀ v : Fin 204, InBanks T v → ¬ InBipartisan T v) ∧
      (∀ v : Fin 204, InBanks T v → ¬ InMarkov T v) ∧
      (∀ v : Fin 204, InSlater T (Nat.zero_lt_succ 203) v → ¬ InCopeland T v) ∧
      (∀ v : Fin 204, InSlater T (Nat.zero_lt_succ 203) v → ¬ InBipartisan T v) ∧
      (∀ v : Fin 204, InSlater T (Nat.zero_lt_succ 203) v → ¬ InMarkov T v) ∧
      (∀ v : Fin 204, InCopeland T v → ¬ InBipartisan T v) ∧
      (∀ v : Fin 204, InCopeland T v → ¬ InMarkov T v) ∧
      (∀ v : Fin 204, InBipartisan T v → ¬ InMarkov T v) := by
  refine ⟨T204, banks_nonempty, slater_nonempty, copeland_nonempty, bipartisan_nonempty,
    markov_nonempty, fun v hv => inUncovered_of_inMarkov T204 v hv,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hba hsl
    rw [slater_unique] at hsl; subst hsl; exact not_banks_zero hba
  · intro v hba hco
    rw [copeland_unique] at hco; subst hco; exact not_banks_one hba
  · intro v hba hbp
    exact not_banks_of_bipartisan v hbp hba
  · intro v hba hma
    rw [markov_unique] at hma; subst hma; exact not_banks_markov hba
  · intro v hsl hco
    rw [slater_unique] at hsl; rw [copeland_unique] at hco; rw [hsl] at hco
    exact absurd hco (by decide)
  · intro v hsl hbp
    rw [slater_unique] at hsl; subst hsl; exact not_bipartisan_zero hbp
  · intro v hsl hma
    rw [slater_unique] at hsl; rw [markov_unique] at hma; rw [hsl] at hma
    exact absurd hma (by decide)
  · intro v hco hbp
    rw [copeland_unique] at hco; subst hco; exact not_bipartisan_one hbp
  · intro v hco hma
    rw [copeland_unique] at hco; rw [markov_unique] at hma; rw [hco] at hma
    exact absurd hma (by decide)
  · intro v hbp hma
    rw [markov_unique] at hma; subst hma; exact not_bipartisan_markov hbp

end FiveWayDisjoint

module

public import FiveWayDisjoint.Defs
public import FiveWayDisjoint.Data
public import FiveWayDisjoint.CopelandBanks

@[expose] public section

/-!
# Exact Markov Set Characterization & Uncovered Inclusion for `T204`

Proves:
1. `isStationary_piStar`: `piStar` satisfies the exact stationary balance equation on all 204 vertices.
2. `stronglyConnected_T204`: every vertex reaches every vertex in 3 steps via `Q12`.
3. Maximum Ratio Principle: any stationary distribution of a strongly connected tournament is
   proportional to `piStar`, yielding `markov_unique : InMarkov T204 v ↔ v = ⟨110, by decide⟩`.
4. `inUncovered_of_inMarkov`: for ANY strict tournament `T`, `InMarkov T v → InUncovered T v`.
-/

namespace FiveWayDisjoint

/-! ## Part 1: Block-Decomposed Verification of `IsStationary T204 piStar` -/

private theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_single_fin12 (b : Fin 12) (c : Nat) :
    ((List.finRange 12).map fun j => if j = b then c else 0).sum = c := by
  have hfr : List.finRange 12 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
    ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
    ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩] := by decide
  rw [hfr]
  rcases b with ⟨bv, hbv⟩
  match bv, hbv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
    simp [List.map_cons, List.sum_cons]

private def piMod (i : Fin 12) (a : Nat) : Nat :=
  if i.val == 2 || i.val == 3 || i.val == 4 then piBG i.val (a < 9)
  else if i.val == 11 then piBlock11 a
  else piAvgBlock i

private theorem piStar_eq_piMod (u : Fin 204) : piStar u = piMod (blockOf u) (localIdx u) := rfl

private def blockMass (j : Fin 12) : Nat :=
  ((List.finRange (w12 j)).map fun k => piMod j k.val).sum

private theorem offsetOf_add_w12_le_m (i : Fin 12) : offsetOf i + w12 i ≤ 204 := by
  revert i; decide

private theorem blockElems_piStar_sum (j : Fin 12) :
    ((blockElems j).map piStar).sum = blockMass j := by
  unfold blockElems blockMass
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, piStar_eq_piMod]
  have hlt : offsetOf j + k.val < 204 := by have := offsetOf_add_w12_le_m j; have := k.isLt; omega
  have hb : blockOf ⟨offsetOf j + k.val, hlt⟩ = j :=
    blockOf_blockElems j _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
  have hl : localIdx ⟨offsetOf j + k.val, hlt⟩ = k.val := by
    unfold localIdx; rw [hb]; dsimp only; omega
  rw [hb, hl]

private def qInflow (i : Fin 12) : Nat :=
  ((List.finRange 12).map fun j => if Q12.beats i j then blockMass j else 0).sum

private def modInflow (i : Fin 12) (a : Nat) : Nat :=
  ((List.finRange (w12 i)).map fun k => if modBeats i a k.val then piMod i k.val else 0).sum

private def qInWeight (i : Fin 12) : Nat :=
  ((List.finRange 12).map fun j => if Q12.beats j i then w12 j else 0).sum

private def modInDeg (i : Fin 12) (a : Nat) : Nat :=
  ((List.finRange (w12 i)).filter fun k => modBeats i k.val a).length

private theorem markovInflow_T204_eq (u : Fin 204) :
    markovInflow T204 piStar u = qInflow (blockOf u) + modInflow (blockOf u) (localIdx u) := by
  unfold markovInflow
  rw [finRange204_eq_allBlocksFlat, allBlocksFlat, sum_map_flatMap]
  have hsplit : ((List.finRange 12).map fun j => ((blockElems j).map fun v => if T204.beats u v then piStar v else 0).sum) =
      ((List.finRange 12).map fun j =>
        (if Q12.beats (blockOf u) j then blockMass j else 0) +
        (if j = blockOf u then modInflow (blockOf u) (localIdx u) else 0)) := by
    apply List.map_congr_left
    intro j _
    by_cases hjb : j = blockOf u
    · subst hjb
      simp only [Q12.irrefl, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      unfold blockElems modInflow
      rw [List.map_map]
      congr 1; apply List.map_congr_left; intro k _
      simp only [Function.comp_apply]
      have hlt : offsetOf (blockOf u) + k.val < 204 := by
        have := offsetOf_add_w12_le_m (blockOf u); have := k.isLt; omega
      have hbk : blockOf ⟨offsetOf (blockOf u) + k.val, hlt⟩ = blockOf u :=
        blockOf_blockElems (blockOf u) _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      have hlk : localIdx ⟨offsetOf (blockOf u) + k.val, hlt⟩ = k.val := by
        unfold localIdx; rw [hbk]; dsimp only; omega
      have hbeats : T204.beats u ⟨offsetOf (blockOf u) + k.val, hlt⟩ = modBeats (blockOf u) (localIdx u) k.val := by
        simp only [T204, t204Beats, hbk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlk]
      have hpi : piStar ⟨offsetOf (blockOf u) + k.val, hlt⟩ = piMod (blockOf u) k.val := by
        rw [piStar_eq_piMod, hbk, hlk]
      rw [hbeats, hpi]
    · simp only [hjb, ↓reduceIte, Nat.add_zero]
      have hne : blockOf u ≠ j := Ne.symm hjb
      have hcongr : ((blockElems j).map fun v => if T204.beats u v then piStar v else 0) =
          ((blockElems j).map fun v => if Q12.beats (blockOf u) j then piStar v else 0) := by
        apply List.map_congr_left; intro v hv
        have hbv := blockOf_blockElems j v hv
        rw [T204_modular u v (by rw [hbv]; exact hne), hbv]
      rw [hcongr]
      cases hq : Q12.beats (blockOf u) j with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hz : ∀ l : List (Fin 204), (l.map fun _ => (0 : Nat)).sum = 0 := by
          intro l; induction l with | nil => rfl | cons _ tl ih => simp [ih]
        exact hz _
      | true =>
        simp only [↓reduceIte]
        exact blockElems_piStar_sum j
  rw [hsplit, sum_map_add, sum_map_single_fin12]
  rfl

private theorem length_filter_flatMap' {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun x => ((f x).filter p).length).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem inDegree_T204_eq (u : Fin 204) :
    inDegree T204 u = qInWeight (blockOf u) + modInDeg (blockOf u) (localIdx u) := by
  unfold inDegree
  rw [finRange204_eq_allBlocksFlat, allBlocksFlat, length_filter_flatMap']
  have hsplit : ((List.finRange 12).map fun j => ((blockElems j).filter fun v => T204.beats v u).length) =
      ((List.finRange 12).map fun j =>
        (if Q12.beats j (blockOf u) then w12 j else 0) +
        (if j = blockOf u then modInDeg (blockOf u) (localIdx u) else 0)) := by
    apply List.map_congr_left
    intro j _
    by_cases hjb : j = blockOf u
    · subst hjb
      simp only [Q12.irrefl, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      unfold blockElems modInDeg
      rw [List.filter_map, List.length_map]
      congr 1; apply List.filter_congr; intro k _
      simp only [Function.comp_apply]
      have hlt : offsetOf (blockOf u) + k.val < 204 := by
        have := offsetOf_add_w12_le_m (blockOf u); have := k.isLt; omega
      have hbk : blockOf ⟨offsetOf (blockOf u) + k.val, hlt⟩ = blockOf u :=
        blockOf_blockElems (blockOf u) _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      have hlk : localIdx ⟨offsetOf (blockOf u) + k.val, hlt⟩ = k.val := by
        unfold localIdx; rw [hbk]; dsimp only; omega
      simp only [T204, t204Beats, hbk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlk]
    · simp only [hjb, ↓reduceIte, Nat.add_zero]
      have hcongr : (blockElems j).filter (fun v => T204.beats v u) =
          (blockElems j).filter (fun _ => Q12.beats j (blockOf u)) := by
        apply List.filter_congr; intro v hv
        have hbv := blockOf_blockElems j v hv
        rw [T204_modular v u (by rw [hbv]; exact hjb), hbv]
      rw [hcongr]
      cases Q12.beats j (blockOf u) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hf : ∀ l : List (Fin 204), (l.filter fun _ => false).length = 0 := by
          intro l; induction l with | nil => rfl | cons _ tl ih => simp [ih]
        exact hf _
      | true =>
        simp only [↓reduceIte]
        have ht : ∀ l : List (Fin 204), (l.filter fun _ => true).length = l.length := by
          intro l; induction l with | nil => rfl | cons _ tl ih => simp [ih]
        rw [ht]; simp [blockElems]
  rw [hsplit, sum_map_add, sum_map_single_fin12]
  rfl

-- Fast per-block verification of stationary balance!
private def checkBlockBalance (i : Fin 12) : Bool :=
  let qi := qInflow i
  let qd := qInWeight i
  (List.finRange (w12 i)).all fun a =>
    qi + modInflow i a.val == (qd + modInDeg i a.val) * piMod i a.val

private theorem balance_b0  : checkBlockBalance ⟨0, by decide⟩ = true := by decide
private theorem balance_b1  : checkBlockBalance ⟨1, by decide⟩ = true := by decide
private theorem balance_b2  : checkBlockBalance ⟨2, by decide⟩ = true := by decide
private theorem balance_b3  : checkBlockBalance ⟨3, by decide⟩ = true := by decide
private theorem balance_b4  : checkBlockBalance ⟨4, by decide⟩ = true := by decide
private theorem balance_b5  : checkBlockBalance ⟨5, by decide⟩ = true := by decide
private theorem balance_b6  : checkBlockBalance ⟨6, by decide⟩ = true := by decide
private theorem balance_b7  : checkBlockBalance ⟨7, by decide⟩ = true := by decide
private theorem balance_b8  : checkBlockBalance ⟨8, by decide⟩ = true := by decide
private theorem balance_b9  : checkBlockBalance ⟨9, by decide⟩ = true := by decide
private theorem balance_b10 : checkBlockBalance ⟨10, by decide⟩ = true := by decide
private theorem balance_b11 : checkBlockBalance ⟨11, by decide⟩ = true := by decide

private theorem checkBlockBalance_all (i : Fin 12) : checkBlockBalance i = true := by
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _  => exact balance_b0
  | 1, _  => exact balance_b1
  | 2, _  => exact balance_b2
  | 3, _  => exact balance_b3
  | 4, _  => exact balance_b4
  | 5, _  => exact balance_b5
  | 6, _  => exact balance_b6
  | 7, _  => exact balance_b7
  | 8, _  => exact balance_b8
  | 9, _  => exact balance_b9
  | 10, _ => exact balance_b10
  | 11, _ => exact balance_b11

theorem isStationary_piStar : IsStationary T204 piStar := by
  refine ⟨⟨⟨110, by decide⟩, by decide⟩, fun u => ?_⟩
  rw [markovInflow_T204_eq u, inDegree_T204_eq u, piStar_eq_piMod u]
  have hchk := checkBlockBalance_all (blockOf u)
  unfold checkBlockBalance at hchk
  rw [List.all_eq_true] at hchk
  have hmem := hchk ⟨localIdx u, localIdx_lt u⟩ (List.mem_finRange _)
  exact beq_iff_eq.mp hmem

private def checkPiModPos : Bool :=
  (List.finRange 12).all fun i => (List.finRange (w12 i)).all fun a => decide (0 < piMod i a.val)

private theorem checkPiModPos_ok : checkPiModPos = true := by decide

private theorem piMod_pos (i : Fin 12) (a : Fin (w12 i)) : 0 < piMod i a.val := by
  have h := checkPiModPos_ok
  unfold checkPiModPos at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_finRange i)
  rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 a (List.mem_finRange a))

theorem piStar_pos (u : Fin 204) : 0 < piStar u := by
  rw [piStar_eq_piMod]
  exact piMod_pos (blockOf u) ⟨localIdx u, localIdx_lt u⟩

private def checkPiModLt : Bool :=
  (List.finRange 12).all fun i =>
    if i == ⟨5, by decide⟩ then true
    else (List.finRange (w12 i)).all fun a => decide (piMod i a.val < piStar ⟨110, by decide⟩)

private theorem checkPiModLt_ok : checkPiModLt = true := by decide

private theorem piMod_lt_markov (i : Fin 12) (hi : i ≠ ⟨5, by decide⟩) (a : Fin (w12 i)) :
    piMod i a.val < piStar ⟨110, by decide⟩ := by
  have h := checkPiModLt_ok
  unfold checkPiModLt at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_finRange i)
  have hne : (i == ⟨5, by decide⟩) = false := beq_false_of_ne hi
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1
  rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 a (List.mem_finRange a))

theorem piStar_lt_of_ne_110 (u : Fin 204) (hu : u ≠ ⟨110, by decide⟩) :
    piStar u < piStar ⟨110, by decide⟩ := by
  have hb : blockOf u ≠ ⟨5, by decide⟩ := by
    intro h
    have hlt := localIdx_lt u
    have hge := offsetOf_le u
    simp only [localIdx, h] at hlt hge
    have hw5 : w12 ⟨5, by decide⟩ = 1 := rfl
    have ho5 : offsetOf ⟨5, by decide⟩ = 110 := rfl
    rw [hw5] at hlt; rw [ho5] at hlt hge
    exact hu (Fin.ext (by dsimp only; omega))
  rw [piStar_eq_piMod u]
  exact piMod_lt_markov (blockOf u) hb ⟨localIdx u, localIdx_lt u⟩

/-! ## Part 2: Strong Connectivity of `T204` in 3 Steps via `Q12` -/

inductive Reachable {n : Nat} (T : Tournament n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reachable T u u
  | step {u v w : Fin n} : T.beats u v = true → Reachable T v w → Reachable T u w

private theorem q12_path3 (i j : Fin 12) :
    ∃ x y : Fin 12, Q12.beats i x = true ∧ Q12.beats x y = true ∧ Q12.beats y j = true := by
  revert i j; decide

private theorem blockOf_repOf_m (i : Fin 12) : blockOf (repOf i) = i := by
  revert i; decide

theorem stronglyConnected_T204 (u v : Fin 204) : Reachable T204 u v := by
  rcases q12_path3 (blockOf u) (blockOf v) with ⟨x, y, h1, h2, h3⟩
  have hne1 : blockOf u ≠ blockOf (repOf x) := by
    rw [blockOf_repOf_m]; intro h; rw [h, Q12.irrefl] at h1; exact absurd h1 (by decide)
  have hne2 : blockOf (repOf x) ≠ blockOf (repOf y) := by
    rw [blockOf_repOf_m, blockOf_repOf_m]; intro h; rw [h, Q12.irrefl] at h2; exact absurd h2 (by decide)
  have hne3 : blockOf (repOf y) ≠ blockOf v := by
    rw [blockOf_repOf_m]; intro h; rw [h, Q12.irrefl] at h3; exact absurd h3 (by decide)
  have e1 : T204.beats u (repOf x) = true := by rw [T204_modular u (repOf x) hne1, blockOf_repOf_m]; exact h1
  have e2 : T204.beats (repOf x) (repOf y) = true := by rw [T204_modular (repOf x) (repOf y) hne2, blockOf_repOf_m, blockOf_repOf_m]; exact h2
  have e3 : T204.beats (repOf y) v = true := by rw [T204_modular (repOf y) v hne3, blockOf_repOf_m]; exact h3
  exact Reachable.step e1 (Reachable.step e2 (Reachable.step e3 (Reachable.refl v)))

/-! ## Part 3: Maximum Ratio Principle & Uniqueness of `MA(T204) = {110}` -/

private theorem exists_min_ratio {n : Nat} (pi piS : Fin n → Nat) (hpos : ∀ v, 0 < piS v) :
    ∀ (l : List (Fin n)), l ≠ [] →
      ∃ u0 : Fin n, u0 ∈ l ∧ ∀ v : Fin n, v ∈ l → pi u0 * piS v ≤ pi v * piS u0 := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons hd tl ih =>
    intro _
    cases tl with
    | nil =>
      refine ⟨hd, List.mem_cons_self, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hm
      · exact Nat.le_refl _
      · cases hm
    | cons hd2 tl2 =>
      obtain ⟨m, hm_mem, hm_min⟩ := ih (by simp)
      by_cases hle : pi hd * piS m ≤ pi m * piS hd
      · refine ⟨hd, List.mem_cons_self, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | htail
        · exact Nat.le_refl _
        · have hmv := hm_min v htail
          have hpm : 0 < piS m := hpos m
          have h1 : pi hd * piS v * piS m ≤ pi v * piS hd * piS m := by
            calc pi hd * piS v * piS m = (pi hd * piS m) * piS v := by rw [Nat.mul_right_comm]
              _ ≤ (pi m * piS hd) * piS v := Nat.mul_le_mul_right _ hle
              _ = (pi m * piS v) * piS hd := by rw [Nat.mul_right_comm]
              _ ≤ (pi v * piS m) * piS hd := Nat.mul_le_mul_right _ hmv
              _ = pi v * piS hd * piS m := by rw [Nat.mul_right_comm]
          exact Nat.le_of_mul_le_mul_right h1 hpm
      · refine ⟨m, List.mem_cons_of_mem hd hm_mem, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | htail
        · omega
        · exact hm_min v htail

private theorem sum_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem sum_eq_imp_mem_eq {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x) (heq : (l.map f).sum = (l.map g).sum) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons] at heq
    have hhd := hle hd List.mem_cons_self
    have htl_le : (tl.map f).sum ≤ (tl.map g).sum := by
      clear ih heq hhd
      induction tl with
      | nil => exact Nat.le_refl 0
      | cons a t ih2 =>
        simp only [List.map_cons, List.sum_cons]
        have ha := hle a (List.mem_cons_of_mem hd List.mem_cons_self)
        have ht := ih2 (fun x hx => hle x (by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem hd (List.mem_cons_of_mem a hx')))
        omega
    have hhd_eq : f hd = g hd := by omega
    have htl_eq : (tl.map f).sum = (tl.map g).sum := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htail
    · exact hhd_eq
    · exact ih (fun y hy => hle y (List.mem_cons_of_mem hd hy)) htl_eq x htail

private theorem min_ratio_step {n : Nat} (T : Tournament n) (pi piS : Fin n → Nat)
    (hpi : IsStationary T pi) (hpiS : IsStationary T piS)
    (u0 : Fin n) (hmin : ∀ v : Fin n, pi u0 * piS v ≤ pi v * piS u0)
    (u v : Fin n) (hu : pi u * piS u0 = pi u0 * piS u) (hbeat : T.beats u v = true) :
    pi v * piS u0 = pi u0 * piS v := by
  -- Multiply stationary equation at u for pi by piS u0, and for piS by pi u0
  have hL : ((List.finRange n).map fun x => (if T.beats u x then pi x else 0) * piS u0).sum =
      inDegree T u * (pi u * piS u0) := by
    rw [sum_map_mul_right, ← Nat.mul_assoc]
    exact congrArg (· * piS u0) (hpi.2 u)
  have hR : ((List.finRange n).map fun x => (if T.beats u x then piS x else 0) * pi u0).sum =
      inDegree T u * (pi u0 * piS u) := by
    rw [sum_map_mul_right, ← Nat.mul_assoc, Nat.mul_right_comm]
    exact congrArg (· * pi u0) (hpiS.2 u)
  have hEq : ((List.finRange n).map fun x => (if T.beats u x then piS x else 0) * pi u0).sum =
      ((List.finRange n).map fun x => (if T.beats u x then pi x else 0) * piS u0).sum := by
    rw [hL, hR, hu]
  have hLe : ∀ x ∈ List.finRange n,
      (if T.beats u x then piS x else 0) * pi u0 ≤ (if T.beats u x then pi x else 0) * piS u0 := by
    intro x _
    cases T.beats u x with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      rw [Nat.mul_comm (piS x) (pi u0)]
      exact hmin x
  have hterm := sum_eq_imp_mem_eq (List.finRange n) _ _ hLe hEq v (List.mem_finRange v)
  simp only [hbeat, ↓reduceIte] at hterm
  rw [Nat.mul_comm (piS v) (pi u0)] at hterm
  exact hterm.symm

private theorem min_ratio_reach {n : Nat} (T : Tournament n) (pi piS : Fin n → Nat)
    (hpi : IsStationary T pi) (hpiS : IsStationary T piS)
    (u0 : Fin n) (hmin : ∀ v : Fin n, pi u0 * piS v ≤ pi v * piS u0)
    {u v : Fin n} (hreach : Reachable T u v) (hu : pi u * piS u0 = pi u0 * piS u) :
    pi v * piS u0 = pi u0 * piS v := by
  induction hreach with
  | refl _ => exact hu
  | step hbeat _ ih =>
    exact ih (min_ratio_step T pi piS hpi hpiS u0 hmin _ _ hu hbeat)

/-- Exact characterization of the Markov set: `MA(T204) = {110}`. -/
theorem markov_unique (v : Fin 204) : InMarkov T204 v ↔ v = ⟨110, by decide⟩ := by
  constructor
  · intro ⟨pi, hstat, hmax⟩
    have hne_l : List.finRange 204 ≠ [] := by decide
    obtain ⟨u0, _, hmin_l⟩ := exists_min_ratio pi piStar piStar_pos (List.finRange 204) hne_l
    have hmin : ∀ x : Fin 204, pi u0 * piStar x ≤ pi x * piStar u0 :=
      fun x => hmin_l x (List.mem_finRange x)
    have hprop : ∀ x : Fin 204, pi x * piStar u0 = pi u0 * piStar x := fun x =>
      min_ratio_reach T204 pi piStar hstat isStationary_piStar u0 hmin
        (stronglyConnected_T204 u0 x) rfl
    -- Since pi is nonzero, pi u0 > 0
    obtain ⟨w, hw_pos⟩ := hstat.1
    have hu0_pos : 0 < pi u0 := by
      have hw_eq := hprop w
      have hws : 0 < piStar u0 := piStar_pos u0
      have hprod : 0 < pi u0 * piStar w := by rw [← hw_eq]; exact Nat.mul_pos hw_pos hws
      exact Nat.pos_of_mul_pos_right hprod
    by_cases hv : v = ⟨110, by decide⟩
    · exact hv
    · have hle := hmax ⟨110, by decide⟩
      have hlt := piStar_lt_of_ne_110 v hv
      have h1 : pi u0 * piStar ⟨110, by decide⟩ ≤ pi u0 * piStar v := by
        rw [← hprop ⟨110, by decide⟩, ← hprop v]
        exact Nat.mul_le_mul_right _ hle
      have h2 : piStar ⟨110, by decide⟩ ≤ piStar v := Nat.le_of_mul_le_mul_left h1 hu0_pos
      omega
  · intro hv; subst hv
    refine ⟨piStar, isStationary_piStar, fun u => ?_⟩
    by_cases hu : u = ⟨110, by decide⟩
    · subst hu; exact Nat.le_refl _
    · exact Nat.le_of_lt (piStar_lt_of_ne_110 u hu)

theorem markov_nonempty : ∃ v : Fin 204, InMarkov T204 v :=
  ⟨⟨110, by decide⟩, (markov_unique ⟨110, by decide⟩).mpr rfl⟩

/-! ## Part 4: General Theorem `MA(T) ⊆ UC(T)` for Every Strict Tournament -/

private theorem outDegree_add_inDegree {n : Nat} (T : Tournament n) (v : Fin n) :
    outDegree T v + inDegree T v + 1 = n := by
  unfold outDegree inDegree
  have hpart : ∀ (l : List (Fin n)), v ∈ l → l.Nodup →
      (l.filter fun u => T.beats v u).length + (l.filter fun u => T.beats u v).length + 1 = l.length := by
    intro l
    induction l with
    | nil => intro hm; cases hm
    | cons hd tl ih =>
      intro hm hnd
      rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_tl⟩
      rcases List.mem_cons.mp hm with rfl | htail
      · simp only [List.filter_cons, T.irrefl, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hsum : ∀ (l' : List (Fin n)), v ∉ l' →
            (l'.filter fun u => T.beats v u).length + (l'.filter fun u => T.beats u v).length = l'.length := by
          intro l'; induction l' with
          | nil => intro _; rfl
          | cons a t ih2 =>
            intro hna
            have hne : v ≠ a := fun h => hna (h ▸ List.mem_cons_self)
            have hnt : v ∉ t := fun h => hna (List.mem_cons_of_mem a h)
            have hasym := T.complete_asym v a hne
            have hih2 := ih2 hnt
            simp only [List.filter_cons, List.length_cons]
            cases hba : T.beats a v with
            | false => rw [hba] at hasym; simp [hasym]; omega
            | true => rw [hba] at hasym; simp [hasym]; omega
        have := hsum tl hnotmem; omega
      · have hne : v ≠ hd := fun h => hnotmem (h ▸ htail)
        have hasym := T.complete_asym v hd hne
        have hih := ih htail hnd_tl
        simp only [List.filter_cons, List.length_cons]
        cases hba : T.beats hd v with
        | false => rw [hba] at hasym; simp [hasym]; omega
        | true => rw [hba] at hasym; simp [hasym]; omega
  have h := hpart (List.finRange n) (List.mem_finRange v) (List.nodup_finRange n)
  rw [List.length_finRange] at h
  exact h

private theorem filter_len_lt_of_covers {n : Nat} (T : Tournament n) (u v : Fin n)
    (hcov : Covers T u v) : outDegree T v + 1 ≤ outDegree T u := by
  unfold outDegree
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  generalize List.finRange n = l at hmem
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · rw [T.irrefl, hcov.1]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle : ∀ (l' : List (Fin n)),
          (l'.filter fun x => T.beats v x).length ≤ (l'.filter fun x => T.beats u x).length := by
        intro l'; induction l' with
        | nil => exact Nat.le_refl 0
        | cons a t ih2 =>
          simp only [List.filter_cons]
          cases hva : T.beats v a with
          | false => cases T.beats u a <;> simp <;> omega
          | true => rw [hcov.2 a hva]; simp; omega
      have := hle tl; omega
    · have hih := ih htail
      cases hvhd : T.beats v hd with
      | false => cases T.beats u hd <;> simp <;> omega
      | true => rw [hcov.2 hd hvhd]; simp; omega

private theorem inflow_ge_of_covers {n : Nat} (T : Tournament n) (pi : Fin n → Nat) (u v : Fin n)
    (hcov : Covers T u v) : markovInflow T pi v + pi v ≤ markovInflow T pi u := by
  unfold markovInflow
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  generalize List.finRange n = l at hmem
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · rw [T.irrefl, hcov.1]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hle : ∀ (l' : List (Fin n)),
          (l'.map fun x => if T.beats v x then pi x else 0).sum ≤
          (l'.map fun x => if T.beats u x then pi x else 0).sum := by
        intro l'; induction l' with
        | nil => exact Nat.le_refl 0
        | cons a t ih2 =>
          simp only [List.map_cons, List.sum_cons]
          cases hva : T.beats v a with
          | false => cases T.beats u a <;> simp <;> omega
          | true => rw [hcov.2 a hva]; simp; omega
      have := hle tl; omega
    · have hih := ih htail
      cases hvhd : T.beats v hd with
      | false => cases T.beats u hd <;> simp <;> omega
      | true => rw [hcov.2 hd hvhd]; simp; omega

/-- Every Markov winner is uncovered (`MA(T) ⊆ UC(T)` for every strict tournament `T`). -/
theorem inUncovered_of_inMarkov {n : Nat} (T : Tournament n) (v : Fin n) (hm : InMarkov T v) :
    InUncovered T v := by
  intro ⟨u, hcov⟩
  rcases hm with ⟨pi, hstat, hmax⟩
  obtain ⟨w, hw_pos⟩ := hstat.1
  have hv_pos : 0 < pi v := Nat.lt_of_lt_of_le hw_pos (hmax w)
  have hdeg_lt := filter_len_lt_of_covers T u v hcov
  have hdu := outDegree_add_inDegree T u
  have hdv := outDegree_add_inDegree T v
  have hin_lt : inDegree T u + 1 ≤ inDegree T v := by omega
  have hflow := inflow_ge_of_covers T pi u v hcov
  rw [hstat.2 u, hstat.2 v] at hflow
  have hle_u : pi u ≤ pi v := hmax u
  have h1 : inDegree T u * pi u ≤ inDegree T u * pi v := Nat.mul_le_mul_left _ hle_u
  have h2 : (inDegree T u + 1) * pi v ≤ inDegree T v * pi v := Nat.mul_le_mul_right _ hin_lt
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

end FiveWayDisjoint

/-
  T330 piece 2249. found/Pnp2249 -- the gap theorem for a whole tableau: step windows and unit clauses
  (gap reduction, window 5 side).

  The unit family of Pnp2248 (one literal, LU index bits) is a third cube-zero test. Completeness
  (unit_complete): if s satisfies the unit clauses and their variables are within the field ranges, the
  honest prover on the multilinear extension of tbOf s is accepted at every weight and random string.
  Soundness (full_sound): for every P with DegLe d F whose read-off table fails the step condition or a
  unit clause, one of the three tests (Boolean value, step windows, units) accepts few (weight, random
  string) pairs, whatever the prover strategies; which one is decided by finite search over the cubes.
    * InRange, units_congr, unit_complete, full_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2248

namespace Found.Pnp2249

set_option autoImplicit false

open DetChain
open LibPoly (Dist)
open Found.Pnp8 (pol allBits)
open Found.Pnp9 (V Steps)
open Found.Pnp2225 (embB)
open Found.Pnp2226 (mleR mle_bool)
open Found.Pnp2228 (PwNe)
open Found.Pnp2231 (accS acnt)
open Found.Pnp2234 (per_mono)
open Found.Pnp2235 (per_comp)
open Found.Pnp2238 (honest)
open Found.Pnp2239 (tsum)
open Found.Pnp2240 (Wb gap_complete gap_sound)
open Found.Pnp2241 (satI)
open Found.Pnp2242 (tbOf tbOf_ok)
open Found.Pnp2243 (sgnI posI S win_no)
open Found.Pnp2244 (MP evM DegLe per_evM)
open Found.Pnp2245 (famG per_famG famG_cube per_famP)
open Found.Pnp2246 (Bt per_Bt tbQ tbQ_ok)
open Found.Pnp2247 (allL cube_t cube_f mono_w)
open Found.Pnp2248 (UnitsOK usgn upos unit_yes unit_no)

/-- The variables of U are within the field ranges. -/
def InRange (LT LW LK : Nat) : List (Bool × V) -> Prop
  | [] => True
  | u :: us => (u.2.1 < 2 ^ LT /\ u.2.2.1 < 2 ^ LW /\ u.2.2.2 < 2 ^ LK) /\ InRange LT LW LK us

theorem units_congr (LT LW LK : Nat) (s : V -> Bool) : forall us : List (Bool × V), InRange LT LW LK us ->
    UnitsOK s us -> UnitsOK (S LT LW LK (tbOf LT LW s)) us
  | [], _, _ => True.intro
  | u :: us, hr, h => by
    refine And.intro ?_ (units_congr LT LW LK s us hr.2 h.2)
    show pol u.1 (tbOf LT LW s (Found.Pnp2242.pk (LT + (LW + LK)) (Found.Pnp2242.addr LT LW LK u.2))) = true
    rw [tbOf_ok LT LW LK s u.2 hr.1.1 hr.1.2.1 hr.1.2.2]
    exact h.1

variable {R : Type} (K : CRing R)

/-- Completeness, unit test. -/
theorem unit_complete (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (LT LW LK LU d : Nat)
    (pts : List R) (hd : Dist pts) (hl : pts.length = 1 + 1 * (1 + (LT + (LW + LK)) * (d + 1)) + 1)
    (U : List (Bool × V)) (hU : 0 < U.length) (hr : InRange LT LW LK U)
    (s : V -> Bool) (hs : UnitsOK s U) (beta rs : List R) (hrs : rs.length = LU) :
    accS K deq (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) LU
      (Wb K (famG K LU (LT + (LW + LK)) (usgn U) (upos LT LW LK U) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) 1) beta)
      (honest K inv pts LU
        (Wb K (famG K LU (LT + (LW + LK)) (usgn U) (upos LT LW LK U) (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z))) 1) beta))
      K.zero rs = true := by
  have hper := per_mono K _ _ (mono_w 1 (LT + (LW + LK)) d) _ _
    (per_famG K LU (LT + (LW + LK)) (LT + (LW + LK)) (usgn U) (upos LT LW LK U)
      (mleR K (LT + (LW + LK)) (fun z => embB K (tbOf LT LW s z)))
      (fun gs hg _ => per_comp K (LT + (LW + LK)) _ _ gs hg) 1)
  refine gap_complete K hK h10 inv hinv deq hdeq _ _ _ hper pts hd hl ?_ beta rs hrs
  intro y hy
  rw [famG_cube K _ _ _ _ _ (tbOf LT LW s) (fun z hz => mle_bool K _ _ z hz) y hy,
    unit_yes LT LW LK U hU _ (units_congr LT LW LK s U hr hs) y]
  rfl

/-- Soundness for a whole tableau: one of the three tests accepts few pairs. -/
theorem full_sound (hK : NoZD K) (h10 : Not (K.one = K.zero))
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hd : PwNe els)
    (delta : List Bool -> Nat -> Bool) (LT LW LK k W T LU d : Nat)
    (hT : T <= 2 ^ LT) (hW : W <= 2 ^ LW) (hk : k <= 2 ^ LK) (U : List (Bool × V)) (hLU : U.length <= 2 ^ LU)
    (P : MP R (LT + (LW + LK))) (hP : DegLe (R := R) d (LT + (LW + LK)) P)
    (hno : Steps (S LT LW LK (tbQ K deq (evM K (LT + (LW + LK)) P))) delta k W T ->
      UnitsOK (S LT LW LK (tbQ K deq (evM K (LT + (LW + LK)) P))) U -> False)
    (Pw Pb Pu : List R -> List R -> List R) :
    tsum els (LT + (LW + LK)) (fun beta => acnt els (LT + (LW + LK))
        (accS K deq (1 + (d + d)) (LT + (LW + LK)) (Wb K (Bt K (evM K (LT + (LW + LK)) P)) beta) (Pb beta) K.zero)) * els.length <=
      ((LT + (LW + LK)) * (1 + (d + d)) + (LT + (LW + LK))) * (els.length ^ (LT + (LW + LK)) * els.length ^ (LT + (LW + LK)))
    \/
    tsum els (LT + (LW + LK) + (k + (k + k))) (fun beta => acnt els (LT + (LW + LK) + (k + (k + k)))
        (accS K deq (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) (LT + (LW + LK) + (k + (k + k)))
          (Wb K (famG K (LT + (LW + LK) + (k + (k + k))) (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
            (evM K (LT + (LW + LK)) P) (k + (k + k) + 1)) beta) (Pw beta) K.zero)) * els.length <=
      ((LT + (LW + LK) + (k + (k + k))) * (1 + (k + (k + k) + 1) * (1 + (LT + (LW + LK)) * (d + 1))) + (LT + (LW + LK) + (k + (k + k)))) *
        (els.length ^ (LT + (LW + LK) + (k + (k + k))) * els.length ^ (LT + (LW + LK) + (k + (k + k))))
    \/
    tsum els LU (fun beta => acnt els LU
        (accS K deq (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) LU
          (Wb K (famG K LU (LT + (LW + LK)) (usgn U) (upos LT LW LK U) (evM K (LT + (LW + LK)) P) 1) beta) (Pu beta) K.zero)) * els.length <=
      (LU * (1 + 1 * (1 + (LT + (LW + LK)) * (d + 1))) + LU) * (els.length ^ LU * els.length ^ LU) := by
  cases hb : allL (fun z => deq (Bt K (evM K (LT + (LW + LK)) P) (z.map (embB K)))) (allBits (LT + (LW + LK))) with
  | false =>
    have ⟨z, hz, hf⟩ := cube_f _ _ hb
    refine Or.inl (gap_sound K hK deq hdeq els hd _ _ _ (per_Bt K d _ _ (per_evM K d _ P hP)) z hz (fun e => ?_) Pb)
    rw [(hdeq _).2 e] at hf
    exact Bool.noConfusion hf
  | true =>
    have hQ : forall z : List Bool, z.length = LT + (LW + LK) ->
        evM K (LT + (LW + LK)) P (z.map (embB K)) = embB K (tbQ K deq (evM K (LT + (LW + LK)) P) z) :=
      fun z hz => tbQ_ok K hK h10 deq hdeq _ z ((hdeq _).1 (cube_t _ _ hb z hz))
    cases hw : allL (fun y => satI (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
        (tbQ K deq (evM K (LT + (LW + LK)) P)) y (k + (k + k) + 1)) (allBits (LT + (LW + LK) + (k + (k + k)))) with
    | false =>
      have ⟨y, hy, hf⟩ := cube_f _ _ hw
      refine Or.inr (Or.inl (gap_sound K hK deq hdeq els hd _ _ _ (per_famP K _ _ d _ _ P hP _) y hy (fun e => ?_) Pw))
      rw [famG_cube K _ _ _ _ _ _ hQ y hy] at e
      have hf' : satI (LT + (LW + LK)) (sgnI delta LT LW LK k W T) (posI LT LW LK k W T)
          (tbQ K deq (evM K (LT + (LW + LK)) P)) y (k + (k + k) + 1) = false := hf
      rw [hf'] at e
      exact h10 e
    | true =>
      cases hu : allL (fun y => satI (LT + (LW + LK)) (usgn U) (upos LT LW LK U)
          (tbQ K deq (evM K (LT + (LW + LK)) P)) y 1) (allBits LU) with
      | true =>
        exact False.elim (hno (win_no delta LT LW LK k W T hT hW hk _ (fun y hy => cube_t _ _ hw y hy))
          (unit_no LT LW LK U LU hLU _ (fun y hy => cube_t _ _ hu y hy)))
      | false =>
        have ⟨y, hy, hf⟩ := cube_f _ _ hu
        refine Or.inr (Or.inr (gap_sound K hK deq hdeq els hd _ _ _ (per_famP K _ _ d _ _ P hP _) y hy (fun e => ?_) Pu))
        rw [famG_cube K _ _ _ _ _ _ hQ y hy] at e
        have hf' : satI (LT + (LW + LK)) (usgn U) (upos LT LW LK U) (tbQ K deq (evM K (LT + (LW + LK)) P)) y 1 = false := hf
        rw [hf'] at e
        exact h10 e

end Found.Pnp2249

#print axioms Found.Pnp2249.InRange
#print axioms Found.Pnp2249.units_congr
#print axioms Found.Pnp2249.unit_complete
#print axioms Found.Pnp2249.full_sound

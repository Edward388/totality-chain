/-
  T330 piece 1007. found/Pnp1007 -- the value of a binary string in unary is computed (route (a)-3,
  toward V0c in P_RM: Kannan's test compares idxB q with idxB p and reads the bit of p at
  idxB (tkL m x); idxB reads the first bit as the highest, so Horner's rule a |-> a + a + b along
  the string gives it, one bit per step, with the accumulator below pow2 of the length).

  hn a y: Horner's rule from a along y. hn_val: hn a y = a * pow2 |y| + idxB y. stH a y: the state
  (tr a, y). gH: one Horner step on states, gH_step. hn_le: a <= hn a y. iterH: after i steps
  from (0, y) the state is (a, y') with hn a y' = idxB y and |y'| + i = |y|. cf_gH: the step is
  computed on pairs. cf_idxU: if Y is computed and pow2 |Y z| + pow2 |Y z| + |Y z| + |Y z| + 8 is at
  most pe B of the input length, then tr (idxB (Y z)) is computed.
    * hn, stH, gH; e3, hn_val, tk0, dp0, lead1, gH_step, e4, hn_le, iterH, cf_gH, cf_idxU.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp998
import found.Pnp775
import found.Owf308
import lib.Semi

namespace Found.Pnp1007

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE cf_fst fE_enc sE_enc cf_pair)
open Found.Owf305 (bitv)
open Found.Pnp775 (idxB)

def hn : Nat -> List Bool -> Nat
  | a, [] => a
  | a, b :: y => hn (a + a + bitv b) y

theorem e3 (a P i b : Nat) : (a + a + b) * P + i = a * (P + P) + (b * P + i) := by lib_nat

theorem hn_val : forall (y : List Bool) (a : Nat), hn a y = a * pow2 y.length + idxB y
  | [], a => by show a = a * 1 + 0; rw [Nat.add_zero, Nat.mul_one]
  | b :: y, a => by
    show hn (a + a + bitv b) y = a * (pow2 y.length + pow2 y.length) + idxB (b :: y)
    rw [hn_val y, e3]
    cases b with
    | false =>
      show a * (pow2 y.length + pow2 y.length) + (0 * pow2 y.length + idxB y) = a * (pow2 y.length + pow2 y.length) + idxB y
      rw [Nat.zero_mul, Nat.zero_add]
    | true =>
      show a * (pow2 y.length + pow2 y.length) + (1 * pow2 y.length + idxB y) =
        a * (pow2 y.length + pow2 y.length) + (pow2 y.length + idxB y)
      rw [Nat.one_mul]

def stH (a : Nat) (y : List Bool) : List Bool := enc (tr a) (enc y [])

def gH (z : List Bool) : List Bool :=
  enc (fE z ++ fE z ++ tr (Found.Owf308.lead (tk 1 (fE (sE z))))) (enc (dp 1 (fE (sE z))) [])

theorem tk0 : forall y : List Bool, tk 0 y = []
  | [] => rfl
  | _ :: _ => rfl

theorem dp0 : forall y : List Bool, dp 0 y = y
  | [] => rfl
  | _ :: _ => rfl

theorem lead1 (b : Bool) (y : List Bool) : Found.Owf308.lead (tk 1 (b :: y)) = bitv b := by
  show Found.Owf308.lead (b :: tk 0 y) = bitv b
  rw [tk0]
  cases b with
  | false => rfl
  | true => rfl

theorem gH_step (a : Nat) (b : Bool) (y : List Bool) : gH (stH a (b :: y)) = stH (a + a + bitv b) y := by
  show enc (fE (stH a (b :: y)) ++ fE (stH a (b :: y)) ++ tr (Found.Owf308.lead (tk 1 (fE (sE (stH a (b :: y)))))))
    (enc (dp 1 (fE (sE (stH a (b :: y))))) []) = enc (tr (a + a + bitv b)) (enc y [])
  unfold stH
  rw [sE_enc, fE_enc, fE_enc, lead1, Found.Owf195.tr_app, Found.Owf195.tr_app]
  show enc (tr (a + a + bitv b)) (enc (dp 0 y) []) = enc (tr (a + a + bitv b)) (enc y [])
  rw [dp0]

theorem e4 (a l : Nat) : a + a + 2 + (l + l + 2 + 0) = a + a + l + l + 4 := by lib_nat

theorem hn_le : forall (y : List Bool) (a : Nat), a <= hn a y
  | [], _ => Nat.le_refl _
  | b :: y, a => Nat.le_trans (Nat.le_trans (Nat.le_add_right a a) (Nat.le_add_right _ _)) (hn_le y (a + a + bitv b))

theorem iterH (y : List Bool) : forall i, i <= y.length ->
    Exists fun a => Exists fun y' => iterL gH i (stH 0 y) = stH a y' /\ hn a y' = idxB y /\ y'.length + i = y.length
  | 0, _ => ⟨0, y, rfl, by rw [hn_val, Nat.zero_mul, Nat.zero_add], rfl⟩
  | i + 1, hi => by
    obtain ⟨a, y', e, hv, hl⟩ := iterH y i (Nat.le_trans (Nat.le_succ i) hi)
    cases y' with
    | nil =>
      have h0 : i = y.length := by rw [← hl]; exact (Nat.zero_add i).symm
      rw [h0] at hi
      exact absurd hi (Nat.not_succ_le_self _)
    | cons b y'' =>
      refine ⟨a + a + bitv b, y'', ?_, hv, ?_⟩
      · rw [Found.Pnp995.iter_succ', e, gH_step]
      · rw [← hl]
        show y''.length + (i + 1) = y''.length + 1 + i
        rw [Nat.add_assoc, Nat.add_comm i 1]

theorem cf_gH : CompF IsE2 gH := by
  have cF : CompF IsE2 fE := cf_mono IsE IsE2 fE cf_fst (fun z h => by obtain ⟨a, b, r, e⟩ := h; exact ⟨a, _, e⟩)
  have cS : CompF IsE2 (fun z => fE (sE z)) := Found.Owf221.cf_snd
  have cT : CompF IsE2 (fun z => tk 1 (fE (sE z))) :=
    Found.Owf275.cf_tk2 IsE2 (fun _ => tr 1) _ (Found.Owf274.cf_one _) cS (fun _ => 1) (fun _ _ => rfl)
  have cL : CompF IsE2 (fun z => tr (Found.Owf308.lead (tk 1 (fE (sE z))))) :=
    cf_comp IsE2 (fun _ => True) _ _ cT (Found.Owf308.cf_lead _) (fun _ _ => True.intro)
  have cD : CompF IsE2 (fun z => dp 1 (fE (sE z))) :=
    Found.Owf275.cf_dp2 IsE2 (fun _ => tr 1) _ (Found.Owf274.cf_one _) cS (fun _ => 1) (fun _ _ => rfl)
  exact Found.Owf274.cf_cons2 IsE2 _ _ (Found.Owf274.cf_app2 IsE2 _ _ (Found.Owf274.cf_app2 IsE2 _ _ cF cF) cL)
    (Found.Owf274.cf_cons2 IsE2 _ _ cD (Found.Owf222.cf_nil _))

theorem cf_idxU (R : List Bool -> Prop) (Y : List Bool -> List Bool) (cY : CompF R Y) (B : PE)
    (hb : forall z, R z -> pow2 (Y z).length + pow2 (Y z).length + (Y z).length + (Y z).length + 8 <= pe B z.length) :
    CompF R (fun z => tr (idxB (Y z))) := by
  have c0 : CompF R (fun z => stH 0 (Y z)) :=
    cf_pair R (fun _ => tr 0) Y (Found.Owf222.cf_nil R) cY
  have cJ : CompF R (fun z => tr (Y z).length) := cf_comp R (fun _ => True) Y _ cY (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cI := Found.Owf229.cf_iterG R IsE2 gH (fun z => stH 0 (Y z)) (fun z => tr (Y z).length) (fun z => (Y z).length)
    cf_gH c0 cJ (fun _ _ => rfl) B (fun z hz i hi => by
      obtain ⟨a, y', e, hv, hl⟩ := iterH (Y z) i (Nat.le_of_lt hi)
      rw [e]
      refine ⟨⟨tr a, y', [], rfl⟩, ?_⟩
      have ha : a <= pow2 (Y z).length := by
        have h1 := hn_le y' a
        rw [hv] at h1
        exact Nat.le_trans h1 (Nat.le_of_lt (Found.Pnp775.idx_lt (Y z)))
      have hy : y'.length <= (Y z).length := by rw [← hl]; exact Nat.le_add_right _ _
      refine Nat.le_trans ?_ (hb z hz)
      unfold stH
      rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len]
      show a + a + 2 + (y'.length + y'.length + 2 + 0) <= _
      exact Nat.le_trans (Nat.le_of_eq (e4 a y'.length))
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha ha) hy) hy) (Nat.le_add_left 4 4)))
  refine cf_ext R _ _ (cf_comp R IsE _ fE cI cf_fst (fun z _ => ?_)) (fun z _ => ?_)
  · obtain ⟨a, y', e, _, _⟩ := iterH (Y z) (Y z).length (Nat.le_refl _)
    rw [e]
    exact ⟨_, _, rfl⟩
  · obtain ⟨a, y', e, hv, hl⟩ := iterH (Y z) (Y z).length (Nat.le_refl _)
    show tr (idxB (Y z)) = fE (iterL gH (Y z).length (stH 0 (Y z)))
    rw [e]
    cases y' with
    | nil =>
      show tr (idxB (Y z)) = fE (enc (tr a) (enc [] []))
      rw [fE_enc, ← hv]
      rfl
    | cons b y'' =>
      have h2 : 0 + (Y z).length < (y''.length + 1) + (Y z).length := Nat.add_lt_add_right (Nat.succ_pos y''.length) _
      rw [Nat.zero_add] at h2
      have h3 : (y''.length + 1) + (Y z).length = (Y z).length := hl
      rw [h3] at h2
      exact absurd h2 (Nat.lt_irrefl _)

end Found.Pnp1007

#print axioms Found.Pnp1007.e3
#print axioms Found.Pnp1007.hn_val
#print axioms Found.Pnp1007.tk0
#print axioms Found.Pnp1007.dp0
#print axioms Found.Pnp1007.lead1
#print axioms Found.Pnp1007.gH_step
#print axioms Found.Pnp1007.e4
#print axioms Found.Pnp1007.hn_le
#print axioms Found.Pnp1007.iterH
#print axioms Found.Pnp1007.cf_gH
#print axioms Found.Pnp1007.cf_idxU

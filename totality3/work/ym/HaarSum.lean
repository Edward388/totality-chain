/-
  ym/HaarSum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8m, part 1): the Haar integral of a polynomial of n links
  is its finite sum over the configurations of ym/LinkInv.
    enc       a configuration of n unit quaternions as the list of its matrices
    lq_enc    the link i of the list is the value vl of the configuration
    int_sum   **∫ F over n links = Σ_x w(x) F(x)** for every polynomial F of degree at most D, when the sum over one link is exact of degree D
  One bound of the degree of F is enough for all the links, because an integral over one link does not raise the degree.
  Lean 4 core only, no axioms.
-/
import ym.ChiExp
import ym.LatKer

namespace HaarSum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LeftInv
open GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap
open TwistGap (H4 V3 qm qc)
open CubLink (DegLe)
open ChiExp (Exa)
open UnitAct (lq)

/-! ## degrees -/

theorem fl (p : Nat → Bool) : ∀ m : List Nat, (m.filter p).length ≤ m.length
  | [] => Nat.le_refl 0
  | a :: m => by
    show (match p a with | true => a :: m.filter p | false => m.filter p).length ≤ m.length + 1
    cases p a with
    | true => exact Nat.succ_le_succ (fl p m)
    | false => exact Nat.le_trans (fl p m) (Nat.le_succ _)

theorem dg_tail (D : Nat) (t : Q × List Nat) (F : MP) (h : DegLe D (t :: F)) : DegLe D F := fun s hs => h s (List.Mem.tail _ hs)

theorem dg_spec (N D : Nat) (ρ : Nat → Q) : ∀ F : MP, DegLe D F → DegLe D (specH N ρ F)
  | [], _ => fun _ h => nomatch h
  | (c, m) :: r, h => fun t ht => by
    have ht' : t ∈ (mulQ c (evMono ρ (fN N m)), fX N m) :: specH N ρ r := ht
    cases ht' with
    | head => exact Nat.le_trans (fl _ m) (h (c, m) (List.Mem.head _))
    | tail _ k => exact dg_spec N D ρ r (dg_tail D _ r h) t k

theorem dg_partH (N D : Nat) (hh : MP → Q) : ∀ F : MP, DegLe D F → DegLe D (partH N hh F)
  | [], _ => fun _ h => nomatch h
  | (c, m) :: r, h => fun t ht => by
    have ht' : t ∈ (mulQ c (hh [(oneQ, m.filter (isX N))]), m.filter (fun v => !isX N v)) :: partH N hh r := ht
    cases ht' with
    | head => exact Nat.le_trans (fl _ m) (h (c, m) (List.Mem.head _))
    | tail _ k => exact dg_partH N D hh r (dg_tail D _ r h) t k

theorem shm (B : Nat) : ∀ m : List Nat, (shiftM B m).length = m.length
  | [] => rfl
  | _ :: m => congrArg (· + 1) (shm B m)
theorem dg_shift (B D : Nat) (F : MP) (h : DegLe D F) : DegLe D (shiftP B F) := fun t ht => by
  obtain ⟨s, hs, e⟩ := LatKer.mem_map' _ t F ht
  rw [e]
  exact Nat.le_trans (Nat.le_of_eq (shm B s.2)) (h s hs)
/-- **an integral over one link does not raise the degree** -/
theorem dg_part (D : Nat) (F : MP) (h : DegLe D F) : DegLe D (partC SU2 haarSU2 F) := dg_shift _ D _ (dg_partH _ D _ F h)

theorem dg_v (k : Nat) : DegLe 1 (mpV k) := fun t ht => by
  have ht' : t ∈ [((oneQ : Q), [k])] := ht
  cases ht' with
  | head => exact Nat.le_refl 1
  | tail _ h => exact nomatch h
theorem dg_n (k : Nat) : DegLe 1 (mpNeg (mpV k)) := dg_sc _ [] 1 _ (fun t ht => by
  show 0 + t.2.length ≤ 1
  rw [Nat.zero_add]
  exact dg_v k t ht)
theorem dg_cond (b : Bool) (P S : MP) (h : DegLe 1 P) (h' : DegLe 1 S) : DegLe 1 (cond b P S) := by
  cases b with
  | true => exact h
  | false => exact h'
theorem dg_quat (v : Nat) : DegLe 1 (quatSub v) :=
  dg_cond _ _ _ (dg_v 0) (dg_cond _ _ _ (dg_v 1) (dg_cond _ _ _ (dg_v 2) (dg_cond _ _ _ (dg_v 3) (dg_cond _ _ _ (dg_n 2) (dg_cond _ _ _ (dg_v 3)
    (dg_cond _ _ _ (dg_v 0) (dg_cond _ _ _ (dg_n 1) (dg_c 1 _))))))))

/-! ## configurations as lists -/

/-- a configuration as the list of its matrices -/
def enc : (n : Nat) → Cf ratR n → List (Nat → Q)
  | 0, _ => []
  | n + 1, x => qv (LinkInv.co x.1.1) :: enc n x.2

theorem enc_len : ∀ n (x : Cf ratR n), (enc n x).length = n
  | 0, _ => rfl
  | n + 1, x => congrArg (· + 1) (enc_len n x.2)
theorem enc_uc : ∀ n (x : Cf ratR n), UC (enc n x)
  | 0, _ => fun _ h => nomatch h
  | n + 1, x => uc_cons _ (co_un x.1) _ (enc_uc n x.2)

theorem ev_v (ρ : Nat → Q) (k : Nat) : evP ρ (mpV k) = ρ k := by
  show ratR.add (ratR.mul ratR.one (ratR.mul (ρ k) ratR.one)) ratR.zero = ρ k
  lib_ring
theorem hq_qv (a : H4 Q) : (⟨qv (LinkInv.co a) 0, ⟨qv (LinkInv.co a) 1, qv (LinkInv.co a) 2, qv (LinkInv.co a) 3⟩⟩ : H4 Q) = a :=
  SheetSum.h4_ext _ _ (ev_v _ 0) (ev_v _ 1) (ev_v _ 2) (ev_v _ 3)
/-- **the values of the links** -/
theorem lq_enc : ∀ n (x : Cf ratR n) i, lq (enc n x) i = vl ratR n x i
  | 0, _, _ => rfl
  | _ + 1, x, 0 => hq_qv x.1.1
  | n + 1, x, i + 1 => lq_enc n x.2 i

/-! ## the integral -/

/-- **two weighted sums are exchanged** -/
theorem I_sw2 {A B : Type} (w : A → Q) (l : List A) (w' : B → Q) (H : A → B → Q) : ∀ m : List B,
    I ratR w' m (fun y => I ratR w l (fun x => H x y)) = I ratR w l (fun x => I ratR w' m (fun y => H x y))
  | [] => by
    have h := I_c ratR w l ratR.zero (fun _ => ratR.zero)
    have z : I ratR w l (fun _ => ratR.zero) = I ratR w l (fun _ => ratR.mul ratR.zero ratR.zero) := I_cg ratR w l _ _ (fun _ => by lib_ring)
    show ratR.zero = I ratR w l (fun _ => ratR.zero)
    rw [z, h]
    generalize I ratR w l (fun _ => ratR.zero) = a
    lib_ring
  | y :: m => by
    show ratR.add (ratR.mul (w' y) (I ratR w l (fun x => H x y))) (I ratR w' m (fun y => I ratR w l (fun x => H x y))) =
      I ratR w l (fun x => ratR.add (ratR.mul (w' y) (H x y)) (I ratR w' m (fun y => H x y)))
    rw [I_ad ratR w l (fun x => ratR.mul (w' y) (H x y)) (fun x => I ratR w' m (fun y => H x y)), I_c ratR w l (w' y) (fun x => H x y), I_sw2 w l w' H m]

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hx : Exa w l D)

include hx in
/-- **the integral over n links is the finite sum** -/
theorem int_sum : ∀ n (F : MP), DegLe D F → integN SU2 haarSU2 n F = I ratR (wn w n) (ln l n) (fun x => evC SU2.N F (enc n x))
  | 0, F, _ => by
    rw [integN_zeroC]
    show evC SU2.N F [] = ratR.add (ratR.mul ratR.one (evC SU2.N F [])) ratR.zero
    generalize evC SU2.N F [] = x
    lib_ring
  | n + 1, F, h => by
    rw [integN_succ]
    refine (int_sum n (partC SU2 haarSU2 F) (dg_part D F h)).trans ?_
    have e : ∀ y : Cf ratR n, evC SU2.N (partC SU2 haarSU2 F) (enc n y) = I ratR w l (fun u => evC SU2.N F (qv (LinkInv.co u.1) :: enc n y)) := fun y => by
      rw [ev_partC SU2 haarSU2 HaarOKSU2.haar_ok]
      show momP (subst quatSub (specH SU2.N (restV SU2 (enc n y)) F)) = _
      exact (hx _ _ (MPIdent.vl_subst MPIdent.vl_quat _) (dg_sub _ dg_quat D _ (dg_spec _ D _ F h)) (fun u => (ev_part F (LinkInv.co u.1) (enc n y)).symm)).symm
    refine (I_cg ratR _ _ _ _ e).trans ?_
    exact (I_sw2 w l (wn w n) (fun u y => evC SU2.N F (qv (LinkInv.co u.1) :: enc n y)) (ln l n)).trans (I_pr ratR w l (wn w n) (ln l n) (fun x => evC SU2.N F (qv (LinkInv.co x.1.1) :: enc n x.2))).symm
end

end HaarSum

#print axioms HaarSum.dg_part
#print axioms HaarSum.lq_enc
#print axioms HaarSum.int_sum

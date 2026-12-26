/-
  ym/ObsRPSum — T45, CL3, local observables, step 11, conclusion in the lattice box: reflection positivity for linear combinations.
  F is a list of pairs (c, l), the observable Σ c l with rational coefficients c and products l of plaquettes at the times 0, ..., m.
    sf         the sum Σ c ψ(l) over the list;  sf_cl  it respects the limit in the order of truncation
    lk_tf      the bilinear form of ym/ObsRP for two linear combinations is the double sum of the forms
    rp_sum     **Σ Σ c d (trace with (reflection of l) × l' inserted) ≥ 0** at every truncation
    rp_box     **in the periodic box with 2 n + 2 n' + 2 m + 6 time steps, Σ Σ c d ⟨(reflection of l) l'⟩ ≥ 0** in the limit of the
               truncation, for the integrals of the box, with 2 n + 1 free steps between an observable and its reflection
               on one side; n' is free, so the number of time steps is any large even number
  Every coupling, every slice, no closed box.  Lean 4 core only, no axioms.
-/
import ym.ObsRP

namespace ObsRPSum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux LatKer BoxKer BoxIter TrBox TrunProd LimLe GSeq
open TwistGap UnitAct
open IntCS (lin ev_lin)
open RadMom (ab ab_add)
open YMChain (Pos)
open ExpRat (cfQ)
open BoxDbl (b2 Vm vsy)
open MultiIns (Pc)
open LocIns (Tp tp_val)
open ObsBox (Ob Ok Wo oq ot obs_cl)
open TimeLay (pr)
open ObsRefl
open ObsRP

/-- the observables: rational linear combinations of products of plaquettes -/
abbrev Lc := List (Q × Ob)

/-- the sum of c ψ(l) -/
def sf : Lc → (Ob → Q) → Q
  | [], _ => ratR.zero
  | e :: F, ψ => ratR.add (ratR.mul e.1 (ψ e.2)) (sf F ψ)

theorem sf_ext (ψ φ : Ob → Q) : ∀ F : Lc, (∀ e, e ∈ F → ψ e.2 = φ e.2) → sf F ψ = sf F φ
  | [], _ => rfl
  | e :: F, h => by
    show ratR.add (ratR.mul e.1 (ψ e.2)) (sf F ψ) = ratR.add (ratR.mul e.1 (φ e.2)) (sf F φ)
    rw [h e (List.Mem.head _), sf_ext ψ φ F (fun a ha => h a (List.Mem.tail _ ha))]

theorem sf_mul (k : Q) (ψ : Ob → Q) : ∀ F : Lc, sf F (fun l => ratR.mul k (ψ l)) = ratR.mul k (sf F ψ)
  | [] => by
    show ratR.zero = ratR.mul k ratR.zero
    lib_ring
  | e :: F => by
    show ratR.add (ratR.mul e.1 (ratR.mul k (ψ e.2))) (sf F (fun l => ratR.mul k (ψ l))) = ratR.mul k (ratR.add (ratR.mul e.1 (ψ e.2)) (sf F ψ))
    rw [sf_mul k ψ F]
    generalize sf F ψ = x
    generalize ψ e.2 = y
    lib_ring

/-! ## limits -/

theorem eq2_rfl (a : Sq) : Eq2 a a := fun δ hδ => ⟨0, fun i => by
  rw [show ratR.add (a (0 + i)) (ratR.neg (a (0 + i))) = ratR.zero from ratR.add_neg _]
  exact ⟨hδ.1, ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) hδ.1⟩⟩

theorem bnd (c : Q) : ∃ b, Pos ratR ratO b ∧ ab ratR ratO c b := by
  have up : ∀ x : Q, ratO.le x (ratR.add x ratR.one) := fun x =>
    ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (show x = ratR.add x ratR.zero by lib_ring)) (ratO.add_le_add _ _ _ _ (ratO.le_refl x) one_nn)
  have key : ∀ x : Q, ratO.le ratR.zero x → Pos ratR ratO (ratR.add x ratR.one) ∧ ratO.le (ratR.neg x) (ratR.add x ratR.one) := fun x hx => by
    refine ⟨?_, ?_⟩
    · have p := pos_add ratR.one x one_pos hx
      rw [show ratR.add ratR.one x = ratR.add x ratR.one from ratR.add_comm _ _] at p
      exact p
    · refine ratO.le_trans _ ratR.zero _ ?_ (ratO.le_trans _ _ _ hx (up x))
      have a := ratO.add_le_add _ _ _ _ hx (ratO.le_refl (ratR.neg x))
      rw [show ratR.add ratR.zero (ratR.neg x) = ratR.neg x by lib_ring, show ratR.add x (ratR.neg x) = ratR.zero from ratR.add_neg x] at a
      exact a
  cases ratO.le_total ratR.zero c with
  | inl h => exact ⟨_, (key c h).1, up c, (key c h).2⟩
  | inr h =>
    have n : ratO.le ratR.zero (ratR.neg c) := by
      have a := UVRec.to_sub ratR ratO _ _ h
      rw [show ratR.add ratR.zero (ratR.neg c) = ratR.neg c by lib_ring] at a
      exact a
    have k := key _ n
    rw [show ratR.neg (ratR.neg c) = c by lib_ring] at k
    exact ⟨_, k.1, k.2, up _⟩

theorem scl_cl (c : Q) (a z : Sq) (h : Eq2 a z) : Eq2 (fun m => ratR.mul c (a m)) (fun m => ratR.mul c (z m)) := fun δ hδ => by
  obtain ⟨b, hb, hc⟩ := bnd c
  obtain ⟨e, he, e2⟩ := part b δ hb hδ
  obtain ⟨m, hm⟩ := h e he
  refine ⟨m, fun i => ?_⟩
  have q := ab_mul2 _ _ _ _ hc (hm i)
  rw [e2] at q
  show ab ratR ratO (ratR.add (ratR.mul c (a (m + i))) (ratR.neg (ratR.mul c (z (m + i))))) δ
  rw [show ratR.add (ratR.mul c (a (m + i))) (ratR.neg (ratR.mul c (z (m + i)))) = ratR.mul c (ratR.add (a (m + i)) (ratR.neg (z (m + i)))) by
    generalize a (m + i) = x
    generalize z (m + i) = y
    lib_ring]
  exact q

theorem sf_cl (A B : Ob → Sq) : ∀ F : Lc, (∀ e, e ∈ F → Eq2 (A e.2) (B e.2)) → Eq2 (fun q => sf F (fun l => A l q)) (fun q => sf F (fun l => B l q))
  | [], _ => eq2_rfl _
  | e :: F, h => add_cl _ _ _ _ (scl_cl e.1 _ _ (h e (List.Mem.head _))) (sf_cl A B F (fun a ha => h a (List.Mem.tail _ ha)))

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q)

/-! ## the form for linear combinations -/

/-- the kernel of a linear combination -/
def LK (q m : Nat) : Lc → MP
  | [] => mpC ratR.zero
  | e :: F => lin e.1 ratR.one (Pc (Sl L) (Wo L g σ q e.2) m) (LK q m F)

theorem tp_lin (d c : Q) (A B : MP) : VE (Sl L) (Tp (Sl L) (lin d c A B)) (lin d c (Tp (Sl L) A) (Tp (Sl L) B)) := fun x y hx hy _ _ => by
  rw [ev_lin, tp_val _ _ x y hx hy, tp_val _ _ x y hx hy, tp_val _ _ x y hx hy, ev_lin]

theorem tf_l (q n n' : Nat) (d c : Q) (A A' B : MP) : TF L g σ q n n' (lin d c A A') B = ratR.add (ratR.mul d (TF L g σ q n n' A B)) (ratR.mul c (TF L g σ q n n' A' B)) := by
  unfold TF
  rw [← SliceFlux.tr_lin]
  exact tr_ext _ _ _ (ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ (tp_lin L d c A A') (ve_refl _ _)) (cmp_l _ d c _ _ _))

theorem tf_r (q n n' : Nat) (d c : Q) (A B B' : MP) : TF L g σ q n n' A (lin d c B B') = ratR.add (ratR.mul d (TF L g σ q n n' A B)) (ratR.mul c (TF L g σ q n n' A B')) := by
  have r := ve_refl (Sl L)
  unfold TF
  rw [← SliceFlux.tr_lin]
  refine tr_ext _ _ _ ?_
  refine ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ (r _) (cmp_ext _ _ _ _ _ (r _) (cmp_l _ d c B B' _))) ?_
  exact ve_tr _ _ _ _ (cmp_ext _ _ _ _ _ (r _) (cmp_r _ d c _ _ _)) (cmp_r _ d c _ _ _)

theorem zz (A : MP) : VE (Sl L) (mpC ratR.zero) (lin ratR.zero ratR.zero A A) := fun x y _ _ _ _ => by
  rw [ev_lin, PlaqMean.ec]
  generalize evC SU2.N A (cat [x, y]) = u
  lib_ring

theorem z2 (a : Q) : ratR.add (ratR.mul ratR.zero a) (ratR.mul ratR.zero a) = ratR.zero := by lib_ring

theorem tf_zl (q n n' : Nat) (B : MP) : TF L g σ q n n' (mpC ratR.zero) B = ratR.zero := by
  have h : TF L g σ q n n' (mpC ratR.zero) B = TF L g σ q n n' (lin ratR.zero ratR.zero B B) B :=
    tr_ext _ _ _ (cmp_ext _ _ _ _ _ (fun x y hx hy ux uy => by
      rw [tp_val _ _ x y hx hy, tp_val _ _ x y hx hy]
      exact zz L B y x hy hx uy ux) (ve_refl _ _))
  rw [h, tf_l]
  exact z2 _

theorem tf_zr (q n n' : Nat) (A : MP) : TF L g σ q n n' A (mpC ratR.zero) = ratR.zero := by
  have r := ve_refl (Sl L)
  have h : TF L g σ q n n' A (mpC ratR.zero) = TF L g σ q n n' A (lin ratR.zero ratR.zero A A) :=
    tr_ext _ _ _ (cmp_ext _ _ _ _ _ (r _) (cmp_ext _ _ _ _ _ (r _) (cmp_ext _ _ _ _ _ (zz L A) (r _))))
  rw [h, tf_r]
  exact z2 _

theorem lk_r (q n n' m : Nat) (A : MP) : ∀ H : Lc, TF L g σ q n n' A (LK L g σ q m H) = sf H (fun l => TF L g σ q n n' A (Pc (Sl L) (Wo L g σ q l) m))
  | [] => tf_zr L g σ q n n' A
  | e :: H => by
    refine (tf_r L g σ q n n' e.1 ratR.one A _ (LK L g σ q m H)).trans ?_
    rw [lk_r q n n' m A H, ratR.one_mul]
    rfl

theorem lk_tf (q n n' m : Nat) (H : Lc) : ∀ F : Lc, TF L g σ q n n' (LK L g σ q m F) (LK L g σ q m H) =
    sf F (fun l => sf H (fun l2 => TF L g σ q n n' (Pc (Sl L) (Wo L g σ q l) m) (Pc (Sl L) (Wo L g σ q l2) m)))
  | [] => tf_zl L g σ q n n' _
  | e :: F => by
    refine (tf_l L g σ q n n' e.1 ratR.one _ (LK L g σ q m F) _).trans ?_
    rw [lk_tf q n n' m H F, lk_r L g σ q n n' m _ H, ratR.one_mul]
    rfl

/-- the last time of the product of an observable and its reflection -/
abbrev tl (n m : Nat) : Nat := m + 1 + 1 + (n + n + 1 + m)

/-- **reflection positivity for linear combinations, at every truncation** -/
theorem rp_sum (q n n' m : Nat) (F : Lc) (hF : ∀ e, e ∈ F → Ok L m e.2) :
    ratO.le ratR.zero (sf F (fun l => sf F (fun l2 => ot L g σ (n' + n' + 1) (tl n m) (rm n m l l2) q))) := by
  have a := tf_nn L g σ q n n' (LK L g σ q m F)
  rw [lk_tf] at a
  have c0 : ∀ k, ratO.le ratR.zero (pr (fun _ => cfQ (od q)) k) := fun k => by
    induction k with
    | zero => exact one_nn
    | succ k ih => exact ratO.mul_nonneg _ _ ih (ExpRat.cfQ_nn (od q))
  have e : sf F (fun l => sf F (fun l2 => ot L g σ (n' + n' + 1) (tl n m) (rm n m l l2) q)) =
      ratR.mul (pr (fun _ => cfQ (od q)) (n' + n' + 1 + 1 + tl n m + 1)) (sf F (fun l => sf F (fun l2 => TF L g σ q n n' (Pc (Sl L) (Wo L g σ q l) m) (Pc (Sl L) (Wo L g σ q l2) m)))) := by
    rw [← sf_mul]
    refine sf_ext _ _ F (fun e he => ?_)
    show sf F (fun l2 => ot L g σ (n' + n' + 1) (tl n m) (rm n m e.2 l2) q) = ratR.mul _ (sf F (fun l2 => TF L g σ q n n' (Pc (Sl L) (Wo L g σ q e.2) m) (Pc (Sl L) (Wo L g σ q l2) m)))
    rw [← sf_mul]
    refine sf_ext _ _ F (fun e' _ => ?_)
    show ot L g σ (n' + n' + 1) (tl n m) (rm n m e.2 e'.2) q = ratR.mul _ (TF L g σ q n n' (Pc (Sl L) (Wo L g σ q e.2) m) (Pc (Sl L) (Wo L g σ q e'.2) m))
    rw [rf_tr L g σ q n n' m e.2 e'.2 (hF e he)]
    rfl
  rw [e]
  exact ratO.mul_nonneg _ _ (c0 _) a

/-! ## the box -/

theorem sh_ok (T m : Nat) : ∀ l : Ob, Ok L m l → Ok L (T + m) (sh T l)
  | [], _ => fun _ h => nomatch h
  | e :: l, hl => fun a ha => by
    have h1 := hl e (List.Mem.head _)
    cases ha with
    | head => exact ⟨h1.1, Nat.add_le_add_left h1.2.1 T, h1.2.2⟩
    | tail _ h => exact sh_ok T m l (ObsBox.ok_tl L m e l hl) a h

theorem app_ok (m : Nat) (l2 : Ob) (h2 : Ok L m l2) : ∀ l : Ob, Ok L m l → Ok L m (l ++ l2)
  | [], _ => h2
  | e :: l, hl => fun a ha => by
    cases ha with
    | head => exact hl e (List.Mem.head _)
    | tail _ h => exact app_ok m l2 h2 l (ObsBox.ok_tl L m e l hl) a h

theorem ok_up (m m' : Nat) (h : m ≤ m') (l : Ob) (hl : Ok L m l) : Ok L m' l := fun a ha => ⟨(hl a ha).1, Nat.le_trans (hl a ha).2.1 h, (hl a ha).2.2⟩

theorem rm_ok (n m : Nat) (l l2 : Ob) (h : Ok L m l) (h2 : Ok L m l2) : Ok L (tl n m) (rm n m l l2) := by
  refine app_ok L _ _ ?_ _ (ok_up L (m + 1) _ ?_ _ (rl_ok L m l h))
  · have a := sh_ok L (m + 1 + 1 + (n + n + 1)) m l2 h2
    rw [show m + 1 + 1 + (n + n + 1) + m = tl n m from Nat.add_assoc _ _ _] at a
    exact a
  · exact Nat.le_trans (Nat.le_succ (m + 1)) (Nat.le_add_right _ _)

/-- **reflection positivity in the periodic box** -/
theorem rp_box (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (n n' m : Nat) (F : Lc) (hF : ∀ e, e ∈ F → Ok L m e.2) :
    Le (fun _ => ratR.zero) (fun q => sf F (fun l => sf F (fun l2 => oq L g σ (n' + n' + 1 + 1 + tl n m) (rm n m l l2) q))) := by
  refine le_tr (fun _ => ratR.zero) (fun q => sf F (fun l => sf F (fun l2 => ot L g σ (n' + n' + 1) (tl n m) (rm n m l l2) q))) _ _ (fun q => rp_sum L g σ q n n' m F hF) (eq2_rfl _) ?_
  refine sf_cl (fun l q => sf F (fun l2 => ot L g σ (n' + n' + 1) (tl n m) (rm n m l l2) q)) (fun l q => sf F (fun l2 => oq L g σ (n' + n' + 1 + 1 + tl n m) (rm n m l l2) q)) F (fun e he => ?_)
  exact sf_cl (fun l2 => ot L g σ (n' + n' + 1) (tl n m) (rm n m e.2 l2)) (fun l2 => oq L g σ (n' + n' + 1 + 1 + tl n m) (rm n m e.2 l2)) F (fun e' he' =>
    obs_cl L g σ hg hσ (n' + n' + 1) (tl n m) _ (rm_ok L n m _ _ (hF e he) (hF e' he')))

end

end ObsRPSum

#print axioms ObsRPSum.scl_cl
#print axioms ObsRPSum.lk_tf
#print axioms ObsRPSum.rp_sum
#print axioms ObsRPSum.rp_box

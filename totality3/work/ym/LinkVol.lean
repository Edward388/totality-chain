/-
  ym/LinkVol — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8b): the integral of a product of functions of
  plaquettes, each of which contains a link that the later ones do not contain.
    s1         the displacement of one link
    avg1       a sum which is invariant under right translations does not change when one link is averaged
    pl_one     the average of f(re of a plaquette) over one of its four links is the sum Z = Σ_u w(u) f(u₀) over one link
    prod_int   **Σ_y w(y) Π_i f(re p_i(y)) = Z^r** for plaquettes p_1, …, p_r and links l_1, …, l_r, if l_i occurs once in p_i and in no
               later p_j: the links are integrated one after the other in any order, not only in that of their numbers
  The invariance is asked for the functions used only (polynomials, for the finite sums of ym/LinkInv).
  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.SliceGp
import ym.PolyInv
import ym.OrbitCell
import ym.FlatStep
import ym.PolyCut

namespace LinkVol

open YMChain UVRec TwistGap SheetSum GaussSum CellLoss PathShift GroupMv PairCube CubeMono PolyInv SliceGp
open RectStokes (qm_assoc qc_qm qm_one one_qm un_mul qn_qc)
open FlatStep (pl)

variable {R : Type} (K : DetChain.CRing R)

/-- the displacement u of the link l -/
def s1 : (n : Nat) → Nat → Un K → Cf K n
  | 0, _, _ => ()
  | n + 1, l, u => (match l with | 0 => u | _ + 1 => (unG K).on, match l with | 0 => (cfG K n).on | l' + 1 => s1 n l' u)

theorem vl_o : ∀ n l, vl K n (cfG K n).on l = qo K
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, l + 1 => vl_o n l

theorem s1_at (u : Un K) : ∀ n l, l < n → vl K n (s1 K n l u) l = u.1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, l + 1, h => s1_at u n l (Nat.lt_of_succ_lt_succ h)

theorem s1_ne (u : Un K) : ∀ n l i, i ≠ l → vl K n (s1 K n l u) i = qo K
  | 0, _, _, _ => rfl
  | _ + 1, 0, 0, h => absurd rfl h
  | n + 1, 0, i + 1, _ => vl_o K n i
  | _ + 1, _ + 1, 0, _ => rfl
  | n + 1, l + 1, i + 1, h => s1_ne u n l i (fun e => h (congrArg Nat.succ e))

section
variable {A H : Type} (G : Gp A) (w : A → R) (l : List A) (v : H → R) (m : List H)

/-- **one more average** -/
theorem avg1 (V1 : sm K v m = K.one) (s : H → A) (F : A → R) (hF : Ri K G w l F) : I K w l F = I K w l (fun y => I K v m (fun u => F (G.mu y (s u)))) := by
  refine Eq.trans ?_ (OrbitCell.sw2 K w l v m (fun u y => F (G.mu y (s u))))
  refine Eq.trans ?_ (I_cg K v m _ _ (fun u => hF (s u))).symm
  refine Eq.trans ?_ (sm_cg K (fun u => K.mul (I K w l F) (v u)) _ (fun u => K.mul_comm _ _) m)
  rw [sm_sc, V1]
  generalize I K w l F = z
  lib_ring
end

theorem qcc (q : H4 R) : qc K (qc K q) = q := by
  have nn : ∀ x : R, K.neg (K.neg x) = x := fun x => by lib_ring
  cases q with | mk a v =>
  cases v with | mk x y z =>
  show (⟨a, ⟨K.neg (K.neg x), K.neg (K.neg y), K.neg (K.neg z)⟩⟩ : H4 R) = ⟨a, ⟨x, y, z⟩⟩
  rw [nn x, nn y, nn z]

/-- the link l occurs once in the plaquette p -/
inductive At (l : Nat) (p : Nat × Nat × Nat × Nat) : Prop
  | a (h : p.1 = l) (h2 : p.2.1 ≠ l) (h3 : p.2.2.1 ≠ l) (h4 : p.2.2.2 ≠ l)
  | b (h1 : p.1 ≠ l) (h : p.2.1 = l) (h3 : p.2.2.1 ≠ l) (h4 : p.2.2.2 ≠ l)
  | c (h1 : p.1 ≠ l) (h2 : p.2.1 ≠ l) (h : p.2.2.1 = l) (h4 : p.2.2.2 ≠ l)
  | d (h1 : p.1 ≠ l) (h2 : p.2.1 ≠ l) (h3 : p.2.2.1 ≠ l) (h : p.2.2.2 = l)
/-- the link l does not occur in the plaquette p -/
structure Av (l : Nat) (p : Nat × Nat × Nat × Nat) : Prop where
  h1 : p.1 ≠ l
  h2 : p.2.1 ≠ l
  h3 : p.2.2.1 ≠ l
  h4 : p.2.2.2 ≠ l

section
variable (w1 : Un K → R) (l1 : List (Un K)) (f : R → R) (hf : Ri K (unG K) w1 l1 (fun u => f u.1.w))

/-- the sum over one link -/
def Z1 : R := I K w1 l1 (fun u => f u.1.w)

include hf in
/-- a link between two unit factors -/
theorem mid (a b : H4 R) (ha : qn K a = K.one) (hb : qn K b = K.one) : I K w1 l1 (fun u => f (qm K a (qm K u.1 b)).w) = Z1 K w1 l1 f := by
  refine Eq.trans (I_cg K w1 l1 _ (fun u => (fun u : Un K => f u.1.w) ((unG K).mu u ⟨qm K b a, un_mul K _ _ hb ha⟩)) (fun u => ?_)) (hf ⟨qm K b a, un_mul K _ _ hb ha⟩)
  show f (qm K a (qm K u.1 b)).w = f (qm K u.1 (qm K b a)).w
  rw [StepCost.re_cyc K a, qm_assoc]

variable (X : Nat → H4 R) (ux : ∀ i, qn K (X i) = K.one) (Xu : Un K → Nat → H4 R) (l : Nat) (e : ∀ u, Xu u l = qm K (X l) u.1) (ne : ∀ u i, i ≠ l → Xu u i = X i)

include hf ux e ne in
/-- **the average over one link of a plaquette** -/
theorem pl_one (p : Nat × Nat × Nat × Nat) (h : At l p) : I K w1 l1 (fun u => f (pl K (Xu u) p)) = Z1 K w1 l1 f := by
  have uc : ∀ q, qn K q = K.one → qn K (qc K q) = K.one := fun q h => (qn_qc K q).trans h
  have um := un_mul K
  obtain ⟨i1, i2, i3, i4⟩ := p
  cases h with
  | a h h2 h3 h4 =>
    subst h
    refine (I_cg K w1 l1 _ (fun u => f (qm K (X i1) (qm K u.1 (qm K (qm K (X i2) (qc K (X i3))) (qc K (X i4))))).w) (fun u => ?_)).trans
      (mid K w1 l1 f hf _ _ (ux _) (um _ _ (um _ _ (ux _) (uc _ (ux _))) (uc _ (ux _))))
    show f (qm K (qm K (qm K (Xu u i1) (Xu u i2)) (qc K (Xu u i3))) (qc K (Xu u i4))).w = _
    rw [e u, ne u i2 h2, ne u i3 h3, ne u i4 h4, qm_assoc, qm_assoc, qm_assoc, qm_assoc]
  | b h1 h h3 h4 =>
    subst h
    refine (I_cg K w1 l1 _ (fun u => f (qm K (qm K (X i1) (X i2)) (qm K u.1 (qm K (qc K (X i3)) (qc K (X i4))))).w) (fun u => ?_)).trans
      (mid K w1 l1 f hf _ _ (um _ _ (ux _) (ux _)) (um _ _ (uc _ (ux _)) (uc _ (ux _))))
    show f (qm K (qm K (qm K (Xu u i1) (Xu u i2)) (qc K (Xu u i3))) (qc K (Xu u i4))).w = _
    rw [e u, ne u i1 h1, ne u i3 h3, ne u i4 h4, qm_assoc, qm_assoc, qm_assoc, qm_assoc]
  | c h1 h2 h h4 =>
    subst h
    refine (I_cg K w1 l1 _ (fun u => f (qm K (qm K (X i4) (X i3)) (qm K u.1 (qc K (qm K (X i1) (X i2))))).w) (fun u => ?_)).trans
      (mid K w1 l1 f hf _ _ (um _ _ (ux _) (ux _)) (uc _ (um _ _ (ux _) (ux _))))
    show f (qc K (qm K (qm K (qm K (Xu u i1) (Xu u i2)) (qc K (Xu u i3))) (qc K (Xu u i4)))).w = _
    rw [e u, ne u i1 h1, ne u i2 h2, ne u i4 h4, qc_qm K (qm K (qm K (X i1) (X i2)) _), qc_qm K (qm K (X i1) (X i2)), qcc, qcc, qm_assoc, qm_assoc]
  | d h1 h2 h3 h =>
    subst h
    refine (I_cg K w1 l1 _ (fun u => f (qm K (X i4) (qm K u.1 (qc K (qm K (qm K (X i1) (X i2)) (qc K (X i3)))))).w) (fun u => ?_)).trans
      (mid K w1 l1 f hf _ _ (ux _) (uc _ (um _ _ (um _ _ (ux _) (ux _)) (uc _ (ux _)))))
    show f (qc K (qm K (qm K (qm K (Xu u i1) (Xu u i2)) (qc K (Xu u i3))) (qc K (Xu u i4)))).w = _
    rw [e u, ne u i1 h1, ne u i2 h2, ne u i3 h3, qc_qm K (qm K (qm K (X i1) (X i2)) _), qcc, qm_assoc]

end

/-- the product of f over the plaquettes -/
def pf (f : R → R) (X : Nat → H4 R) : List (Nat × (Nat × Nat × Nat × Nat)) → R
  | [] => K.one
  | q :: r => K.mul (f (pl K X q.2)) (pf f X r)

/-- the i-th link occurs once in the i-th plaquette and in no later one -/
def Pe (n o : Nat) : List (Nat × (Nat × Nat × Nat × Nat)) → Prop
  | [] => True
  | q :: r => q.1 < n ∧ At (o + q.1) q.2 ∧ (∀ q', q' ∈ r → Av (o + q.1) q'.2) ∧ Pe n o r

section
variable (n o : Nat) (w1 : Un K → R) (l1 : List (Un K)) (W1 : sm K w1 l1 = K.one) (f : R → R) (hf : Ri K (unG K) w1 l1 (fun u => f u.1.w))
variable (w : Cf K n → R) (l : List (Cf K n)) (W : sm K w l = K.one) (X : Cf K n → Nat → H4 R) (ux : ∀ y i, qn K (X y i) = K.one)
  (e : ∀ y k u, k < n → X ((cfG K n).mu y (s1 K n k u)) (o + k) = qm K (X y (o + k)) u.1)
  (ne : ∀ y k u i, i ≠ o + k → X ((cfG K n).mu y (s1 K n k u)) i = X y i)

include ne in
theorem pf_av (y : Cf K n) (k : Nat) (u : Un K) : ∀ r : List (Nat × (Nat × Nat × Nat × Nat)), (∀ q', q' ∈ r → Av (o + k) q'.2) →
    pf K f (X ((cfG K n).mu y (s1 K n k u))) r = pf K f (X y) r
  | [], _ => rfl
  | q :: r, h => by
    show K.mul (f (pl K _ q.2)) (pf K f _ r) = K.mul (f (pl K _ q.2)) (pf K f _ r)
    have a := h q (List.Mem.head _)
    have b : pl K (X ((cfG K n).mu y (s1 K n k u))) q.2 = pl K (X y) q.2 := by
      unfold FlatStep.pl
      rw [ne y k u _ a.h1, ne y k u _ a.h2, ne y k u _ a.h3, ne y k u _ a.h4]
    rw [b, pf_av y k u r (fun q' h' => h q' (List.Mem.tail _ h'))]

include W1 hf W ux e ne in
/-- **the links are integrated one after the other** -/
theorem prod_int : ∀ r : List (Nat × (Nat × Nat × Nat × Nat)), Pe n o r → (∀ r', r'.length ≤ r.length → Ri K (cfG K n) w l (fun y => pf K f (X y) r')) →
    I K w l (fun y => pf K f (X y) r) = PolyCut.pw K (Z1 K w1 l1 f) r.length
  | [], _, _ => by
    show sm K (fun y => K.mul (w y) K.one) l = K.one
    refine Eq.trans (sm_cg K _ _ (fun y => ?_) l) W
    rw [K.mul_comm, K.one_mul]
  | q :: r, h, hr => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine (avg1 K (cfG K n) w l w1 l1 W1 (fun u => s1 K n q.1 u) _ (hr (q :: r) (Nat.le_refl _))).trans ?_
    have st : ∀ y, I K w1 l1 (fun u => pf K f (X ((cfG K n).mu y (s1 K n q.1 u))) (q :: r)) = K.mul (Z1 K w1 l1 f) (pf K f (X y) r) := fun y => by
      refine (I_cg K w1 l1 _ (fun u => K.mul (pf K f (X y) r) (f (pl K (X ((cfG K n).mu y (s1 K n q.1 u))) q.2))) (fun u => ?_)).trans ?_
      · show K.mul (f (pl K (X ((cfG K n).mu y (s1 K n q.1 u))) q.2)) (pf K f (X ((cfG K n).mu y (s1 K n q.1 u))) r) = _
        rw [pf_av K n o f X ne y q.1 u r h3, K.mul_comm]
      · rw [I_c, pl_one K w1 l1 f hf (X y) (ux y) (fun u => X ((cfG K n).mu y (s1 K n q.1 u))) (o + q.1) (fun u => e y q.1 u h1) (fun u i hi => ne y q.1 u i hi) q.2 h2, K.mul_comm]
    refine (I_cg K w l _ _ st).trans ?_
    rw [I_c, prod_int r h4 (fun r' h' => hr r' (Nat.le_trans h' (Nat.le_succ _)))]
    rfl
end

end LinkVol

#print axioms LinkVol.s1_at
#print axioms LinkVol.s1_ne
#print axioms LinkVol.avg1
#print axioms LinkVol.pl_one
#print axioms LinkVol.prod_int

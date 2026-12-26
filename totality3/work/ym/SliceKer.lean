/-
  ym/SliceKer — T45, CL1-b3, step 4b, route 3: transfer kernels on slices of S links with values in SU(2), as polynomials in 2S links.
    pk          the blocks i and j of a configuration of n blocks, as arguments of a kernel
    cmp         the composition (A∘B)(x, y) = ∫ A(x, z) B(z, y) dz;  assoc: it is associative
    kp          the powers K_1 = W, K_(n+1) = W∘K_n;  kp_add: K_(n+1+m+1) = K_(n+1)∘K_(m+1);  kp_sym: symmetric if W is
    tr_cmp      tr(A∘B) = ∫∫ A(x, y) B(x, y) for A symmetric
    log_conv    **(tr K_(n+m))² ≤ tr K_(2n) · tr K_(2m)** for every symmetric kernel W and n, m ≥ 1
  No reflection positivity is used, only the symmetry of W; no constant depends on S.  The partition function of a periodic box with n
  time steps is tr K_n for the kernel of one step; that identification is not made here.  Lean 4 core only, no axioms.
-/
import ym.SlabInt
import ym.TransLink

namespace SliceKer

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink

abbrev Cf := List (Nat → Q)

/-! ## blocks -/

theorem apnil : ∀ c : Cf, c ++ [] = c
  | [] => rfl
  | σ :: c => congrArg (List.cons σ) (apnil c)

theorem gt_lo : ∀ (u c : Cf) (d : Nat), d < u.length → gt (u ++ c) d = gt u d
  | [], _, d, h => absurd h (Nat.not_lt_zero d)
  | _ :: _, _, 0, _ => rfl
  | _ :: u, c, d + 1, h => gt_lo u c d (Nat.lt_of_succ_lt_succ h)

theorem gt_hi : ∀ (u c : Cf) (e : Nat), gt (u ++ c) (u.length + e) = gt c e
  | [], c, e => by
    show gt c (0 + e) = gt c e
    rw [Nat.zero_add]
  | σ :: u, c, e => by
    show gt (σ :: (u ++ c)) (u.length + 1 + e) = gt c e
    rw [show u.length + 1 + e = (u.length + e) + 1 by lib_nat]
    exact gt_hi u c e

theorem gt_out : ∀ (c : Cf) (e : Nat), gt c (c.length + e) = fun _ => oneQ
  | [], _ => rfl
  | σ :: c, e => by
    show gt (σ :: c) (c.length + 1 + e) = _
    rw [show c.length + 1 + e = (c.length + e) + 1 by lib_nat]
    exact gt_out c e

/-- the configuration made of the blocks of L -/
def cat : List Cf → Cf
  | [] => []
  | x :: L => x ++ cat L

def nb : List Cf → Nat → Cf
  | [], _ => []
  | x :: _, 0 => x
  | _ :: L, i + 1 => nb L i

/-- all blocks have S links -/
def Bk (S : Nat) (L : List Cf) : Prop := ∀ x, x ∈ L → x.length = S

theorem bk_cons {S : Nat} {x : Cf} {L : List Cf} (hx : x.length = S) (h : Bk S L) : Bk S (x :: L) := fun y hy => by
  cases hy with
  | head => exact hx
  | tail _ k => exact h y k

theorem bk_nil (S : Nat) : Bk S [] := fun _ h => nomatch h

theorem gt_cat (S : Nat) : ∀ (L : List Cf) (i e : Nat), Bk S L → e < S → i < L.length → gt (cat L) (i * S + e) = gt (nb L i) e
  | [], i, _, _, _, h => absurd h (Nat.not_lt_zero i)
  | x :: L, 0, e, hb, he, _ => by
    rw [Nat.zero_mul, Nat.zero_add]
    exact gt_lo x (cat L) e (by rw [hb x (List.Mem.head _)]; exact he)
  | x :: L, i + 1, e, hb, he, hi => by
    have hx := hb x (List.Mem.head _)
    rw [show (i + 1) * S + e = S + (i * S + e) by lib_nat]
    have q := gt_hi x (cat L) (i * S + e)
    rw [hx] at q
    exact q.trans (gt_cat S L i e (fun y hy => hb y (List.Mem.tail _ hy)) he (Nat.lt_of_succ_lt_succ hi))

theorem cat_len (S : Nat) : ∀ L : List Cf, Bk S L → (cat L).length = L.length * S
  | [], _ => (Nat.zero_mul S).symm
  | x :: L, hb => by
    have a : ∀ u c : Cf, (u ++ c).length = u.length + c.length := fun u c => by
      induction u with
      | nil => exact (Nat.zero_add _).symm
      | cons σ u ih =>
        show (u ++ c).length + 1 = u.length + 1 + c.length
        rw [ih]
        lib_nat
    show (x ++ cat L).length = (L.length + 1) * S
    rw [a, cat_len S L (fun y hy => hb y (List.Mem.tail _ hy)), hb x (List.Mem.head _)]
    lib_nat

theorem cat_uc : ∀ L : List Cf, (∀ x, x ∈ L → UC x) → UC (cat L)
  | [], _ => uc_nil
  | x :: L, h => uc_app x (cat L) (h x (List.Mem.head _)) (cat_uc L (fun y hy => h y (List.Mem.tail _ hy)))

/-! ## renaming blocks -/

theorem ev_ren (σ : Nat → Nat) (F : MP) (c c' : Cf) (h : ∀ d, gt c (σ d) = gt c' d) : evC SU2.N (renP (TransLink.renV 8 σ) F) c = evC SU2.N F c' := by
  show evP (valOf 8 c) (renP (TransLink.renV 8 σ) F) = evP (valOf 8 c') F
  rw [ev_renP]
  refine evP_ext (fun v => ?_) F
  obtain ⟨d, r, hr, e⟩ := dec8 v
  rw [e, TransLink.isRen 8 σ d r hr]
  exact (val_gt c (σ d) r hr).trans ((congrFun (h d) r).trans (val_gt c' d r hr).symm)

/-- the block map of pk -/
def sp (S n i j d : Nat) : Nat := cond (Nat.blt d S) (i * S + d) (cond (Nat.blt d (S + S)) (j * S + (d - S)) (n * S + d))

/-- F as a function of the blocks i and j among n blocks -/
def pk (S n i j : Nat) (F : MP) : MP := renP (TransLink.renV 8 (sp S n i j)) F

theorem sp_lo (S n i j d : Nat) (h : d < S) : sp S n i j d = i * S + d := by
  unfold sp
  rw [HaarSwap.blt_t h]
  rfl

theorem sp_mi (S n i j e : Nat) (h : e < S) : sp S n i j (S + e) = j * S + e := by
  unfold sp
  rw [HaarSwap.blt_f (Nat.le_add_right S e), HaarSwap.blt_t (Nat.add_lt_add_left h S), LibNatSub.add_sub_l]
  rfl

theorem sp_hi (S n i j f : Nat) : sp S n i j (S + (S + f)) = n * S + (S + (S + f)) := by
  unfold sp
  rw [HaarSwap.blt_f (Nat.le_add_right S (S + f)), HaarSwap.blt_f (by
    rw [show S + (S + f) = S + S + f by lib_nat]
    exact Nat.le_add_right (S + S) f)]
  rfl

theorem pk_val (S : Nat) (L : List Cf) (i j : Nat) (F : MP) (hb : Bk S L) (hi : i < L.length) (hj : j < L.length) (bi : (nb L i).length = S) (bj : (nb L j).length = S) :
    evC SU2.N (pk S L.length i j F) (cat L) = evC SU2.N F (cat [nb L i, nb L j]) := by
  have b2 : Bk S [nb L i, nb L j] := bk_cons bi (bk_cons bj (bk_nil S))
  refine ev_ren _ F _ _ (fun d => ?_)
  cases Nat.lt_or_ge d S with
  | inl h =>
    rw [sp_lo S _ i j d h, gt_cat S L i d hb h hi]
    have q := gt_cat S [nb L i, nb L j] 0 d b2 h (Nat.succ_pos 1)
    rw [Nat.zero_mul, Nat.zero_add] at q
    exact q.symm
  | inr h =>
    obtain ⟨e, ee⟩ := LibNatSub.le_ex h
    rw [ee]
    cases Nat.lt_or_ge e S with
    | inl g =>
      rw [sp_mi S _ i j e g, gt_cat S L j e hb g hj]
      have q := gt_cat S [nb L i, nb L j] 1 e b2 g (Nat.lt_succ_self 1)
      rw [Nat.one_mul] at q
      exact q.symm
    | inr g =>
      obtain ⟨f, ef⟩ := LibNatSub.le_ex g
      rw [ef, sp_hi, ← cat_len S L hb, gt_out]
      have q := gt_out (cat [nb L i, nb L j]) f
      rw [cat_len S _ b2, show [nb L i, nb L j].length * S + f = S + (S + f) by
        show 2 * S + f = _
        lib_nat] at q
      exact q.symm

/-! ## integrals with parameters -/

/-- the links from n on replaced by the values c -/
def fz (n : Nat) (c : Cf) (F : MP) : MP := subst (fun v => cond (Nat.blt v (8 * n)) (mpV v) (mpC (valOf 8 c (v - 8 * n)))) F

theorem fz_val (n : Nat) (c w : Cf) (F : MP) (hw : w.length = n) : evC SU2.N (fz n c F) w = evC SU2.N F (w ++ c) := by
  show evP (valOf 8 w) (fz n c F) = evP (valOf 8 (w ++ c)) F
  unfold fz
  rw [evP_subst]
  refine evP_ext (fun v => ?_) F
  obtain ⟨d, r, hr, e⟩ := dec8 v
  rw [e]
  cases Nat.lt_or_ge d n with
  | inl h =>
    rw [HaarSwap.blt_t (show d * 8 + r < 8 * n by
      rw [Nat.mul_comm 8 n]
      exact TwistBox.mix d n r 8 h hr)]
    show evP (valOf 8 w) (mpV (d * 8 + r)) = _
    rw [evP_V, val_gt w d r hr, val_gt (w ++ c) d r hr, gt_lo w c d (by rw [hw]; exact h)]
  | inr h =>
    obtain ⟨f, ef⟩ := LibNatSub.le_ex h
    rw [ef, val_gt (w ++ c) (n + f) r hr, show (n + f) * 8 + r = 8 * n + (f * 8 + r) by lib_nat, HaarSwap.blt_f (Nat.le_add_right (8 * n) _), LibNatSub.add_sub_l]
    show evP (valOf 8 w) (mpC (valOf 8 c (f * 8 + r))) = _
    rw [evP_C, val_gt c f r hr, ← hw, gt_hi]

/-- the inner integral as an integral -/
theorem iL_fz (n : Nat) (F : MP) (c : Cf) : evC SU2.N (iL n F) c = integN SU2 haarSU2 n (fz n c F) := by
  have a := int_iL 0 n (fz n c F)
  rw [Nat.add_zero, integN_zeroC] at a
  rw [a]
  refine iL_ext n F (fz n c F) c [] (fun u hu _ => ?_)
  rw [apnil, fz_val n c u F hu]

theorem iL_add (m : Nat) : ∀ (n : Nat) (F : MP), iL (n + m) F = iL m (iL n F)
  | 0, F => by
    rw [Nat.zero_add]
    rfl
  | n + 1, F => by
    rw [show n + 1 + m = (n + m) + 1 by lib_nat]
    exact iL_add m n (partC SU2 haarSU2 F)

theorem split : ∀ (n m : Nat) (c : Cf), c.length = n + m → UC c → ∃ u v : Cf, c = u ++ v ∧ u.length = n ∧ v.length = m ∧ UC u ∧ UC v
  | 0, m, c, h, uc => ⟨[], c, rfl, rfl, by rw [h, Nat.zero_add], uc_nil, uc⟩
  | n + 1, m, [], h, _ => by
    rw [show n + 1 + m = (n + m) + 1 by lib_nat] at h
    exact Nat.noConfusion h
  | n + 1, m, σ :: c, h, uc => by
    rw [show n + 1 + m = (n + m) + 1 by lib_nat] at h
    obtain ⟨u, v, e, hu, hv, uu, uv⟩ := split n m c (Nat.succ.inj h) (fun x hx => uc x (List.Mem.tail _ hx))
    refine ⟨σ :: u, v, congrArg (List.cons σ) e, congrArg Nat.succ hu, hv, fun x hx => ?_, uv⟩
    cases hx with
    | head => exact uc σ (List.Mem.head _)
    | tail _ k => exact uu x k

theorem sp_inv (S d : Nat) (h : d < S + S) : sp S 2 1 0 (sp S 2 1 0 d) = d := by
  cases Nat.lt_or_ge d S with
  | inl g => rw [sp_lo S 2 1 0 d g, Nat.one_mul, sp_mi S 2 1 0 d g, Nat.zero_mul, Nat.zero_add]
  | inr g =>
    obtain ⟨e, ee⟩ := LibNatSub.le_ex g
    have he : e < S := by
      rw [ee] at h
      exact WSplit.lt_of_blt (by
        cases Nat.lt_or_ge e S with
        | inl k => exact HaarSwap.blt_t k
        | inr k => exact absurd (Nat.lt_of_lt_of_le h (Nat.add_le_add_left k S)) (Nat.lt_irrefl _))
    rw [ee, sp_mi S 2 1 0 e he, Nat.zero_mul, Nat.zero_add, sp_lo S 2 1 0 e he, Nat.one_mul]

theorem sp_lt (S d : Nat) (h : d < S + S) : sp S 2 1 0 d < S + S := by
  cases Nat.lt_or_ge d S with
  | inl g =>
    rw [sp_lo S 2 1 0 d g, Nat.one_mul]
    exact Nat.add_lt_add_left g S
  | inr g =>
    obtain ⟨e, ee⟩ := LibNatSub.le_ex g
    cases Nat.lt_or_ge e S with
    | inl k =>
      rw [ee, sp_mi S 2 1 0 e k, Nat.zero_mul, Nat.zero_add]
      exact Nat.lt_of_lt_of_le k (Nat.le_add_right S S)
    | inr k =>
      rw [ee] at h
      exact absurd (Nat.lt_of_lt_of_le h (Nat.add_le_add_left k S)) (Nat.lt_irrefl _)

theorem sp_bk (S d : Nat) (h : sp S 2 1 0 d < S + S) : d < S + S := by
  cases Nat.lt_or_ge d (S + S) with
  | inl g => exact g
  | inr g =>
    obtain ⟨f, ef⟩ := LibNatSub.le_ex g
    rw [ef, show S + S + f = S + (S + f) by lib_nat, sp_hi, show 2 * S + (S + (S + f)) = S + S + (S + (S + f)) by lib_nat] at h
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right (S + S) _) h) (Nat.lt_irrefl _)

/-- **Fubini for two blocks with parameters** -/
theorem fub (S : Nat) (G G' : MP) (c : Cf) (h : ∀ u v : Cf, u.length = S → v.length = S → UC u → UC v → evC SU2.N G (u ++ (v ++ c)) = evC SU2.N G' (v ++ (u ++ c))) :
    evC SU2.N (iL S (iL S G)) c = evC SU2.N (iL S (iL S G')) c := by
  rw [← iL_add, ← iL_add, iL_fz, iL_fz, ← integN_ren SU2 haarSU2 (S + S) (Nat.succ_pos 7) (sp S 2 1 0) (sp S 2 1 0) (TransLink.renV 8 (sp S 2 1 0))
    ⟨sp_lt S, sp_inv S, fun d h => sp_inv S d (sp_bk S d h)⟩ (TransLink.isRen 8 (sp S 2 1 0)) (fz (S + S) c G')]
  refine int_eq (S + S) _ _ (fun w hw uw => ?_)
  obtain ⟨u, v, e, hu, hv, uu, uv⟩ := split S S w hw uw
  have as : ∀ a b d : Cf, (a ++ b) ++ d = a ++ (b ++ d) := fun a b d => by
    induction a with
    | nil => rfl
    | cons σ a ih => exact congrArg (List.cons σ) ih
  have ln : (v ++ u).length = S + S := by
    have q := cat_len S [v, u] (bk_cons hv (bk_cons hu (bk_nil S)))
    have q' : (v ++ (u ++ [])).length = 2 * S := q
    rw [apnil] at q'
    rw [q']
    lib_nat
  have p := pk_val S [u, v] 1 0 (fz (S + S) c G') (bk_cons hu (bk_cons hv (bk_nil S))) (Nat.lt_succ_self 1) (Nat.succ_pos 1) hv hu
  have p' : evC SU2.N (renP (TransLink.renV 8 (sp S 2 1 0)) (fz (S + S) c G')) (u ++ (v ++ [])) = evC SU2.N (fz (S + S) c G') (v ++ (u ++ [])) := p
  rw [apnil, apnil] at p'
  rw [fz_val _ c w G hw, e]
  refine Eq.trans ?_ p'.symm
  rw [fz_val _ c (v ++ u) G' ln, as, as]
  exact h u v hu hv uu uv

/-! ## kernels -/

/-- equal values at unit configurations -/
def VE (S : Nat) (A B : MP) : Prop := ∀ x y : Cf, x.length = S → y.length = S → UC x → UC y → evC SU2.N A (cat [x, y]) = evC SU2.N B (cat [x, y])

/-- a symmetric kernel -/
def Sy (S : Nat) (A : MP) : Prop := ∀ x y : Cf, x.length = S → y.length = S → UC x → UC y → evC SU2.N A (cat [x, y]) = evC SU2.N A (cat [y, x])

/-- the composition -/
def cmp (S : Nat) (A B : MP) : MP := iL S (mpMul (pk S 3 1 0 A) (pk S 3 0 2 B))

theorem b3 {S : Nat} {x y z : Cf} (hx : x.length = S) (hy : y.length = S) (hz : z.length = S) : Bk S [x, y, z] := bk_cons hx (bk_cons hy (bk_cons hz (bk_nil S)))

theorem b4 {S : Nat} {x y z w : Cf} (hx : x.length = S) (hy : y.length = S) (hz : z.length = S) (hw : w.length = S) : Bk S [x, y, z, w] := bk_cons hx (b3 hy hz hw)

/-- the integrand of the composition -/
theorem cmp_in (S : Nat) (A B : MP) (z x y : Cf) (hz : z.length = S) (hx : x.length = S) (hy : y.length = S) :
    evC SU2.N (mpMul (pk S 3 1 0 A) (pk S 3 0 2 B)) (z ++ cat [x, y]) = ratR.mul (evC SU2.N A (cat [x, z])) (evC SU2.N B (cat [z, y])) := by
  rw [evC_mul SU2]
  have a : evC SU2.N (pk S 3 1 0 A) (z ++ cat [x, y]) = evC SU2.N A (cat [x, z]) := pk_val S [z, x, y] 1 0 A (b3 hz hx hy) (show 1 < 3 by decide) (show 0 < 3 by decide) hx hz
  have b : evC SU2.N (pk S 3 0 2 B) (z ++ cat [x, y]) = evC SU2.N B (cat [z, y]) := pk_val S [z, x, y] 0 2 B (b3 hz hx hy) (show 0 < 3 by decide) (show 2 < 3 by decide) hz hy
  rw [a, b]
  rfl

theorem cmp_ext (S : Nat) (A A' B B' : MP) (hA : VE S A A') (hB : VE S B B') : VE S (cmp S A B) (cmp S A' B') := fun x y hx hy ux uy =>
  iL_ext S _ _ _ _ (fun z hz uz => by
    rw [cmp_in S A B z x y hz hx hy, cmp_in S A' B' z x y hz hx hy, hA x z hx hz ux uz, hB z y hz hy uz uy])

/-- **associativity** -/
theorem assoc (S : Nat) (A B C : MP) : VE S (cmp S (cmp S A B) C) (cmp S A (cmp S B C)) := fun x y hx hy ux uy => by
  have v4 : ∀ (a b c d : Cf) (i j : Nat) (F : MP), a.length = S → b.length = S → c.length = S → d.length = S → (hi : i < 4) → (hj : j < 4) →
      (nb [a, b, c, d] i).length = S → (nb [a, b, c, d] j).length = S → evC SU2.N (pk S 4 i j F) (a ++ (b ++ cat [c, d])) = evC SU2.N F (cat [nb [a, b, c, d] i, nb [a, b, c, d] j]) :=
    fun a b c d i j F ha hb hc hd hi hj bi bj => pk_val S [a, b, c, d] i j F (b4 ha hb hc hd) hi hj bi bj
  -- the integrand over (z, w) for the left side: C(w,y) (A(x,z) B(z,w))
  have l : evC SU2.N (cmp S (cmp S A B) C) (cat [x, y]) = evC SU2.N (iL S (iL S (mpMul (pk S 4 1 3 C) (mpMul (pk S 4 2 0 A) (pk S 4 0 1 B))))) (cat [x, y]) := by
    refine iL_ext S _ _ _ _ (fun w hw uw => ?_)
    rw [cmp_in S (cmp S A B) C w x y hw hx hy, iL_mul S (pk S 4 1 3 C) _ (w ++ cat [x, y]) (evC SU2.N C (cat [w, y])) (fun z hz _ =>
      v4 z w x y 1 3 C hz hw hx hy (by decide) (by decide) hw hy)]
    refine (ratR.mul_comm _ _).trans (congrArg (ratR.mul _) ?_)
    refine iL_ext S _ _ _ _ (fun z hz uz => ?_)
    rw [cmp_in S A B z x w hz hx hw, evC_mul SU2, v4 z w x y 2 0 A hz hw hx hy (by decide) (by decide) hx hz, v4 z w x y 0 1 B hz hw hx hy (by decide) (by decide) hz hw]
    rfl
  -- the integrand over (w, z) for the right side: A(x,z) (B(z,w) C(w,y))
  have r : evC SU2.N (cmp S A (cmp S B C)) (cat [x, y]) = evC SU2.N (iL S (iL S (mpMul (pk S 4 2 1 A) (mpMul (pk S 4 1 0 B) (pk S 4 0 3 C))))) (cat [x, y]) := by
    refine iL_ext S _ _ _ _ (fun z hz uz => ?_)
    rw [cmp_in S A (cmp S B C) z x y hz hx hy, iL_mul S (pk S 4 2 1 A) _ (z ++ cat [x, y]) (evC SU2.N A (cat [x, z])) (fun w hw _ =>
      v4 w z x y 2 1 A hw hz hx hy (by decide) (by decide) hx hz)]
    refine congrArg (ratR.mul _) ?_
    refine iL_ext S _ _ _ _ (fun w hw uw => ?_)
    rw [cmp_in S B C w z y hw hz hy, evC_mul SU2, v4 w z x y 1 0 B hw hz hx hy (by decide) (by decide) hz hw, v4 w z x y 0 3 C hw hz hx hy (by decide) (by decide) hw hy]
    rfl
  rw [l, r]
  refine fub S _ _ _ (fun z w hz hw _ _ => ?_)
  rw [evC_mul SU2, evC_mul SU2, evC_mul SU2, evC_mul SU2, v4 z w x y 1 3 C hz hw hx hy (by decide) (by decide) hw hy, v4 z w x y 2 0 A hz hw hx hy (by decide) (by decide) hx hz,
    v4 z w x y 0 1 B hz hw hx hy (by decide) (by decide) hz hw, v4 w z x y 2 1 A hw hz hx hy (by decide) (by decide) hx hz,
    v4 w z x y 1 0 B hw hz hx hy (by decide) (by decide) hz hw, v4 w z x y 0 3 C hw hz hx hy (by decide) (by decide) hw hy]
  show ratR.mul (evC SU2.N C (cat [w, y])) (ratR.mul (evC SU2.N A (cat [x, z])) (evC SU2.N B (cat [z, w]))) =
    ratR.mul (evC SU2.N A (cat [x, z])) (ratR.mul (evC SU2.N B (cat [z, w])) (evC SU2.N C (cat [w, y])))
  generalize evC SU2.N C (cat [w, y]) = p
  generalize evC SU2.N A (cat [x, z]) = q
  generalize evC SU2.N B (cat [z, w]) = s
  lib_ring

/-- kp n is the kernel of n + 1 steps -/
def kp (S : Nat) (V : MP) : Nat → MP
  | 0 => V
  | n + 1 => cmp S V (kp S V n)

theorem ve_refl (S : Nat) (A : MP) : VE S A A := fun _ _ _ _ _ _ => rfl

theorem kp_add (S : Nat) (V : MP) (m : Nat) : ∀ n, VE S (kp S V (n + m + 1)) (cmp S (kp S V n) (kp S V m))
  | 0 => by
    rw [Nat.zero_add]
    exact ve_refl S _
  | n + 1 => fun x y hx hy ux uy => by
    rw [show n + 1 + m + 1 = (n + m + 1) + 1 by lib_nat]
    exact (cmp_ext S V V _ _ (ve_refl S V) (kp_add S V m n) x y hx hy ux uy).trans (assoc S V (kp S V n) (kp S V m) x y hx hy ux uy).symm

/-- the transpose of a composition of symmetric kernels -/
theorem cmp_tr (S : Nat) (A B : MP) (hA : Sy S A) (hB : Sy S B) (x y : Cf) (hx : x.length = S) (hy : y.length = S) (ux : UC x) (uy : UC y) :
    evC SU2.N (cmp S A B) (cat [x, y]) = evC SU2.N (cmp S B A) (cat [y, x]) :=
  iL_ext S _ _ _ _ (fun z hz uz => by
    rw [cmp_in S A B z x y hz hx hy, cmp_in S B A z y x hz hy hx, hA x z hx hz ux uz, hB z y hz hy uz uy]
    exact ratR.mul_comm _ _)

theorem kp_sym (S : Nat) (V : MP) (hV : Sy S V) : ∀ n, Sy S (kp S V n)
  | 0 => hV
  | n + 1 => fun x y hx hy ux uy => by
    have a := cmp_tr S V (kp S V n) hV (kp_sym S V hV n) x y hx hy ux uy
    exact a.trans (kp_add S V 0 n y x hy hx uy ux).symm

/-- the trace -/
def tr (S : Nat) (A : MP) : Q := integN SU2 haarSU2 S (pk S 1 0 0 A)

theorem pk1 (S : Nat) (A : MP) (x : Cf) (hx : x.length = S) : evC SU2.N (pk S 1 0 0 A) x = evC SU2.N A (cat [x, x]) := by
  have p : evC SU2.N (pk S 1 0 0 A) (x ++ []) = _ := pk_val S [x] 0 0 A (bk_cons hx (bk_nil S)) (Nat.succ_pos 0) (Nat.succ_pos 0) hx hx
  rw [apnil] at p
  exact p

theorem tr_ext (S : Nat) (A B : MP) (h : VE S A B) : tr S A = tr S B := int_eq S _ _ (fun x hx ux => by
  rw [pk1 S A x hx, pk1 S B x hx]
  exact h x x hx hx ux ux)

/-- **the trace of a composition** -/
theorem tr_cmp (S : Nat) (A B : MP) (hA : Sy S A) : tr S (cmp S A B) = integN SU2 haarSU2 (S + S) (mpMul A B) := by
  rw [int_iL S S]
  refine int_eq S _ _ (fun x hx ux => ?_)
  rw [pk1 S _ x hx]
  refine iL_ext S _ _ _ _ (fun z hz uz => ?_)
  rw [cmp_in S A B z x x hz hx hx, hA x z hx hz ux uz, evC_mul SU2]
  show ratR.mul (evC SU2.N A (z ++ (x ++ []))) (evC SU2.N B (z ++ (x ++ []))) = _
  rw [apnil]
  rfl

/-- **the traces of the powers are log-convex**, with no constant -/
theorem log_conv (S : Nat) (V : MP) (hV : Sy S V) (n m : Nat) :
    ratO.le (ratR.mul (tr S (kp S V (n + m + 1))) (tr S (kp S V (n + m + 1)))) (ratR.mul (tr S (kp S V (n + n + 1))) (tr S (kp S V (m + m + 1)))) := by
  have t : ∀ a b, tr S (kp S V (a + b + 1)) = integN SU2 haarSU2 (S + S) (mpMul (kp S V a) (kp S V b)) := fun a b =>
    (tr_ext S _ _ (kp_add S V b a)).trans (tr_cmp S _ _ (kp_sym S V hV a))
  rw [t n m, t n n, t m m]
  exact IntCS.int_cs (S + S) _ _

end SliceKer

#print axioms SliceKer.pk_val
#print axioms SliceKer.fub
#print axioms SliceKer.assoc
#print axioms SliceKer.kp_add
#print axioms SliceKer.tr_cmp
#print axioms SliceKer.log_conv

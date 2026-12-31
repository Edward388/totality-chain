/-
  lib/MonicQuot.lean — T46 shared library (G1593): the ring R[x]/(G) for any monic G = x^r + g, deg g < r, r = N + 1,
  over any commutative ring (elements are the r coefficients, LibTPoly.TP R N).

    Supp f D        f i = 0 for i ≥ D
    gm g r w        G ∗ w = g ∗ w + x^r·w
    Cong u v        u − v = G ∗ w for some w of bounded support (congruence modulo G)
    step / fred     one reduction x^r ↦ −g, iterated n times
    step_cong       h ≡ step h;  fred_cong  h ≡ fred n h;  fred_supp  deg h < r + n ⇒ deg (fred n h) < r
    cong_mul        u ≡ v ⇒ u ∗ C ≡ v ∗ C;  cong_add, cong_symm, cong_trans
    uniq            deg (G ∗ w) < r ⇒ w = 0   (G monic)
    cong_eq         u ≡ v, deg u, deg v < r ⇒ u = v
    qR N g          CRing (TP R N) with product fred N (A ∗ B)
    mul_char        any reduction f of A ∗ B (deg f < r, A ∗ B ≡ f) is the product
  Special cases: g = −c (Kummer, x^r = c), g = −x − c (Artin–Schreier, x^r = x + c).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KumRing

namespace LibMonicQuot
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing

variable {R : Type} (K : CRing R)

def Supp (f : Nat → R) (D : Nat) : Prop := ∀ i, D ≤ i → f i = K.zero

theorem shN_smul (c : R) : ∀ (r : Nat) (f : Nat → R) (i : Nat),
    shN K r (fun j => K.mul c (f j)) i = K.mul c (shN K r f i)
  | 0, _, _ => rfl
  | _ + 1, _, 0 => by show K.zero = K.mul c K.zero; lib_ring
  | r + 1, f, i + 1 => shN_smul c r f i

theorem shN_add : ∀ (r : Nat) (f f' : Nat → R) (i : Nat),
    shN K r (fun j => K.add (f j) (f' j)) i = K.add (shN K r f i) (shN K r f' i)
  | 0, _, _, _ => rfl
  | _ + 1, _, _, 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | r + 1, f, f', i + 1 => shN_add r f f' i

theorem shN_zero : ∀ (r : Nat) (f : Nat → R) (i : Nat), (∀ j, f j = K.zero) → shN K r f i = K.zero
  | 0, f, i, h => h i
  | _ + 1, _, 0, _ => rfl
  | r + 1, f, i + 1, h => shN_zero r f i h

theorem cv_zero_r (f g : Nat → R) (hg : ∀ j, g j = K.zero) (k : Nat) : cv K f g k = K.zero :=
  (cv_comm K k f g).trans (cv_zero_f K g f hg k)

/-- x^r commutes with convolution. -/
theorem cv_shN (r : Nat) (w C : Nat → R) (k : Nat) : cv K (shN K r w) C k = shN K r (cv K w C) k := by
  cases Nat.lt_or_ge k r with
  | inl hk => rw [cv_shN_lo K r w C k hk, shN_lo K r _ k hk]
  | inr hk =>
    obtain ⟨j, hj⟩ := le_split r k hk
    rw [hj, cv_shN_hi, shN_hi]

theorem supp_cv {f g : Nat → R} {a b : Nat} (hf : Supp K f a) (hg : Supp K g b) : Supp K (cv K f g) (a + b) :=
  fun i hi => cv_supp K i a b f g hf hg (Nat.le_succ_of_le hi)

theorem supp_mono {f : Nat → R} {D E : Nat} (h : Supp K f D) (hDE : D ≤ E) : Supp K f E :=
  fun i hi => h i (Nat.le_trans hDE hi)

/-- G ∗ w with G = g + x^r. -/
def gm (g : Nat → R) (r : Nat) (w : Nat → R) (i : Nat) : R := K.add (cv K g w i) (shN K r w i)

theorem gm_add (g : Nat → R) (r : Nat) (w w' : Nat → R) (i : Nat) :
    gm K g r (fun j => K.add (w j) (w' j)) i = K.add (gm K g r w i) (gm K g r w' i) := by
  unfold gm; rw [cv_add_r, shN_add]
  generalize cv K g w i = a; generalize cv K g w' i = b; generalize shN K r w i = c; generalize shN K r w' i = d; lib_ring

theorem gm_smul (g : Nat → R) (r : Nat) (c : R) (w : Nat → R) (i : Nat) :
    gm K g r (fun j => K.mul c (w j)) i = K.mul c (gm K g r w i) := by
  unfold gm; rw [cv_smul_r, shN_smul]
  generalize cv K g w i = a; generalize shN K r w i = b; lib_ring

theorem gm_zero (g : Nat → R) (r : Nat) (w : Nat → R) (hw : ∀ j, w j = K.zero) (i : Nat) : gm K g r w i = K.zero := by
  unfold gm; rw [cv_zero_r K g w hw, shN_zero K r w i hw]; lib_ring

theorem gm_cv (g : Nat → R) (r : Nat) (w C : Nat → R) (k : Nat) :
    cv K (gm K g r w) C k = gm K g r (cv K w C) k := by
  show cv K (fun i => K.add (cv K g w i) (shN K r w i)) C k = K.add (cv K g (cv K w C) k) (shN K r (cv K w C) k)
  rw [cv_add_l, cv_shN]
  exact congrArg (fun z => K.add z (shN K r (cv K w C) k)) (cv_assoc K k g w C)

/-- congruence modulo G -/
def Cong (g : Nat → R) (r : Nat) (u v : Nat → R) : Prop :=
  ∃ w : Nat → R, ∃ D : Nat, Supp K w D ∧ ∀ i, u i = K.add (v i) (gm K g r w i)

theorem cong_pt (g : Nat → R) (r : Nat) {u v : Nat → R} (h : ∀ i, u i = v i) : Cong K g r u v :=
  ⟨fun _ => K.zero, 0, fun _ _ => rfl, fun i => by
    rw [h i, gm_zero K g r _ (fun _ => rfl) i]; generalize v i = a; lib_ring⟩

theorem cong_trans (g : Nat → R) (r : Nat) {u v x : Nat → R} (h1 : Cong K g r u v) (h2 : Cong K g r v x) : Cong K g r u x :=
  match h1, h2 with
  | ⟨w, D, hw, e⟩, ⟨w', D', hw', e'⟩ =>
    ⟨fun j => K.add (w' j) (w j), D + D', fun i hi => by
      show K.add (w' i) (w i) = K.zero
      rw [hw i (Nat.le_trans (Nat.le_add_right D D') hi), hw' i (Nat.le_trans (Nat.le_add_left D' D) hi)]; lib_ring,
     fun i => by
      rw [e i, e' i, gm_add]
      generalize x i = a; generalize gm K g r w i = b; generalize gm K g r w' i = c; lib_ring⟩

theorem cong_symm (g : Nat → R) (r : Nat) {u v : Nat → R} (h : Cong K g r u v) : Cong K g r v u :=
  match h with
  | ⟨w, D, hw, e⟩ =>
    ⟨fun j => K.mul (K.neg K.one) (w j), D, fun i hi => by
      show K.mul (K.neg K.one) (w i) = K.zero
      rw [hw i hi]; lib_ring,
     fun i => by
      rw [e i, gm_smul]
      generalize v i = a; generalize gm K g r w i = b; lib_ring⟩

theorem cong_add (g : Nat → R) (r : Nat) {u v u' v' : Nat → R} (h : Cong K g r u v) (h' : Cong K g r u' v') :
    Cong K g r (fun i => K.add (u i) (u' i)) (fun i => K.add (v i) (v' i)) :=
  match h, h' with
  | ⟨w, D, hw, e⟩, ⟨w', D', hw', e'⟩ =>
    ⟨fun j => K.add (w j) (w' j), D + D', fun i hi => by
      show K.add (w i) (w' i) = K.zero
      rw [hw i (Nat.le_trans (Nat.le_add_right D D') hi), hw' i (Nat.le_trans (Nat.le_add_left D' D) hi)]; lib_ring,
     fun i => by
      show K.add (u i) (u' i) = K.add (K.add (v i) (v' i)) (gm K g r (fun j => K.add (w j) (w' j)) i)
      rw [e i, e' i, gm_add]
      generalize v i = a; generalize v' i = a'; generalize gm K g r w i = b; generalize gm K g r w' i = c; lib_ring⟩

/-- **Congruences multiply.** -/
theorem cong_mul (g : Nat → R) (r : Nat) {u v : Nat → R} (h : Cong K g r u v) (C : Nat → R) {E : Nat} (hC : Supp K C E) :
    Cong K g r (cv K u C) (cv K v C) :=
  match h with
  | ⟨w, D, hw, e⟩ =>
    ⟨cv K w C, D + E, supp_cv K hw hC, fun k => by
      rw [cv_ext K k u (fun i => K.add (v i) (gm K g r w i)) C C e (fun _ => rfl), cv_add_l, gm_cv]⟩

/-- one reduction step x^r ↦ −g (r = N + 1) -/
def step (g : Nat → R) (N : Nat) (h : Nat → R) (i : Nat) : R :=
  K.add (lowP K N h i) (K.neg (cv K g (upP N h) i))

theorem split_lu (N : Nat) (h : Nat → R) (i : Nat) : h i = K.add (lowP K N h i) (shN K (N + 1) (upP N h) i) := by
  cases Nat.lt_or_ge N i with
  | inl hi =>
    obtain ⟨j, hj⟩ := le_split (N + 1) i hi
    rw [show lowP K N h i = K.zero from coeff_zero K N _ i hi, hj, shN_hi]
    show h (j + (N + 1)) = K.add K.zero (h (j + (N + 1))); generalize h (j + (N + 1)) = a; lib_ring
  | inr hi =>
    show h i = K.add (coeff K N (build N h) i) _
    rw [coeff_build K N h i hi, shN_lo K (N + 1) _ i (Nat.lt_succ_of_le hi)]; generalize h i = a; lib_ring

theorem supp_up {N D : Nat} {h : Nat → R} (hh : Supp K h D) : Supp K (upP N h) D :=
  fun i hi => hh (i + (N + 1)) (Nat.le_trans hi (Nat.le_add_right i (N + 1)))

theorem step_cong (g : Nat → R) (N : Nat) {h : Nat → R} {D : Nat} (hh : Supp K h D) :
    Cong K g (N + 1) h (step K g N h) :=
  ⟨upP N h, D, supp_up K hh, fun i => by
    rw [split_lu K N h i]
    show K.add (lowP K N h i) (shN K (N + 1) (upP N h) i)
      = K.add (K.add (lowP K N h i) (K.neg (cv K g (upP N h) i))) (K.add (cv K g (upP N h) i) (shN K (N + 1) (upP N h) i))
    generalize lowP K N h i = a; generalize cv K g (upP N h) i = b; generalize shN K (N + 1) (upP N h) i = c; lib_ring⟩

theorem step_supp (g : Nat → R) (N : Nat) (hg : Supp K g (N + 1)) {h : Nat → R} {D : Nat} (hh : Supp K h D) :
    Supp K (step K g N h) (N + 1 + D) := fun i hi => by
  show K.add (coeff K N (build N h) i) (K.neg (cv K g (upP N h) i)) = K.zero
  rw [coeff_zero K N _ i (Nat.le_trans (Nat.le_add_right (N + 1) D) hi), supp_cv K hg (supp_up K hh) i hi]; lib_ring

theorem step_supp1 (g : Nat → R) (N n : Nat) (hg : Supp K g (N + 1)) {h : Nat → R} (hh : Supp K h (N + 1 + n + 1)) :
    Supp K (step K g N h) (N + 1 + n) := fun i hi => by
  have hu : Supp K (upP N h) (n + 1) := fun j hj =>
    hh (j + (N + 1)) (by
      rw [show N + 1 + n + 1 = (n + 1) + (N + 1) by lib_nat]; exact Nat.add_le_add_right hj (N + 1))
  show K.add (coeff K N (build N h) i) (K.neg (cv K g (upP N h) i)) = K.zero
  rw [coeff_zero K N _ i (Nat.le_trans (Nat.le_add_right (N + 1) n) hi),
    cv_supp K i (N + 1) (n + 1) g (upP N h) hg hu
      (by rw [show N + 1 + (n + 1) = (N + 1 + n) + 1 by lib_nat]; exact Nat.succ_le_succ hi)]
  lib_ring

/-- n reduction steps -/
def fred (g : Nat → R) (N : Nat) : Nat → (Nat → R) → Nat → R
  | 0, h => h
  | n + 1, h => fred g N n (step K g N h)

theorem fred_supp (g : Nat → R) (N : Nat) (hg : Supp K g (N + 1)) :
    ∀ (n : Nat) (h : Nat → R), Supp K h (N + 1 + n) → Supp K (fred K g N n h) (N + 1)
  | 0, _, hh => hh
  | n + 1, h, hh => fred_supp g N hg n (step K g N h) (step_supp1 K g N n hg hh)

theorem fred_cong (g : Nat → R) (N : Nat) (hg : Supp K g (N + 1)) :
    ∀ (n : Nat) (h : Nat → R) (D : Nat), Supp K h D → Cong K g (N + 1) h (fred K g N n h)
  | 0, _, _, _ => cong_pt K g (N + 1) (fun _ => rfl)
  | n + 1, h, D, hh => cong_trans K g (N + 1) (step_cong K g N hh)
      (fred_cong g N hg n (step K g N h) (N + 1 + D) (step_supp K g N hg hh))

/-- **Uniqueness (G monic).** If G ∗ w has degree < r then w = 0. -/
theorem uniq (g : Nat → R) (N : Nat) (hg : Supp K g (N + 1)) (w : Nat → R)
    (H : ∀ i, N + 1 ≤ i → gm K g (N + 1) w i = K.zero) : ∀ D, Supp K w D → ∀ i, w i = K.zero
  | 0, hw => fun i => hw i (Nat.zero_le i)
  | j + 1, hw => uniq g N hg w H j (fun i hi => by
      cases Nat.eq_or_lt_of_le hi with
      | inl he =>
        rw [← he]
        have e := H (j + (N + 1)) (Nat.le_add_left _ _)
        have z := cv_supp K (j + (N + 1)) (N + 1) (j + 1) g w hg hw
          (Nat.le_of_eq (show N + 1 + (j + 1) = j + (N + 1) + 1 by lib_nat))
        unfold gm at e; rw [z, shN_hi] at e
        rw [show w j = K.add K.zero (w j) by generalize w j = a; lib_ring]; exact e
      | inr hl => exact hw i hl)

/-- **Congruent reduced sequences are equal.** -/
theorem cong_eq (g : Nat → R) (N : Nat) (hg : Supp K g (N + 1)) {u v : Nat → R} (h : Cong K g (N + 1) u v)
    (hu : Supp K u (N + 1)) (hv : Supp K v (N + 1)) : ∀ i, u i = v i :=
  match h with
  | ⟨w, D, hw, e⟩ => by
    have H : ∀ i, N + 1 ≤ i → gm K g (N + 1) w i = K.zero := fun i hi => by
      have e1 := e i
      rw [hu i hi, hv i hi] at e1
      rw [show gm K g (N + 1) w i = K.add K.zero (gm K g (N + 1) w i) by generalize gm K g (N + 1) w i = a; lib_ring]
      exact e1.symm
    have w0 := uniq K g N hg w H D hw
    intro i
    rw [e i, gm_zero K g (N + 1) w w0 i]; generalize v i = a; lib_ring

theorem supp_coeff (N : Nat) (A : TP R N) : Supp K (coeff K N A) (N + 1) := fun i hi => coeff_zero K N A i hi

theorem coeff_build_s (N : Nat) {f : Nat → R} (hf : Supp K f (N + 1)) (i : Nat) : coeff K N (build N f) i = f i := by
  cases Nat.lt_or_ge N i with
  | inl hi => rw [coeff_zero K N _ i hi, hf i hi]
  | inr hi => exact coeff_build K N f i hi

theorem supp_cv2 (N : Nat) {f f' : Nat → R} (hf : Supp K f (N + 1)) (hf' : Supp K f' (N + 1)) :
    Supp K (cv K f f') (N + 1 + N) := fun i hi =>
  cv_supp K i (N + 1) (N + 1) f f' hf hf'
    (by rw [show N + 1 + (N + 1) = (N + 1 + N) + 1 by lib_nat]; exact Nat.succ_le_succ hi)

/-- reductions of congruent products agree -/
theorem fred_eq (g : Nat → R) (N : Nat) (hg : Supp K g (N + 1)) {u v : Nat → R}
    (hu : Supp K u (N + 1 + N)) (hv : Supp K v (N + 1 + N)) (h : Cong K g (N + 1) u v) (i : Nat) :
    fred K g N N u i = fred K g N N v i :=
  cong_eq K g N hg
    (cong_trans K g (N + 1) (cong_symm K g (N + 1) (fred_cong K g N hg N u _ hu))
      (cong_trans K g (N + 1) h (fred_cong K g N hg N v _ hv)))
    (fred_supp K g N hg N u hu) (fred_supp K g N hg N v hv) i

/-- **The ring R[x]/(x^r + g)**, r = N + 1, deg g < r. -/
def qR (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1)) : CRing (TP R N) where
  add A B := build N (fun k => K.add (coeff K N A k) (coeff K N B k))
  mul A B := build N (fred K g N N (cv K (coeff K N A) (coeff K N B)))
  neg A := build N (fun k => K.neg (coeff K N A k))
  zero := build N (fun _ => K.zero)
  one := build N (dl K K.one)
  add_assoc A B C := build_ext N _ _ (fun k hk => by
    rw [coeff_build K N _ k hk, coeff_build K N _ k hk]; exact K.add_assoc _ _ _)
  add_comm A B := build_ext N _ _ (fun k _ => K.add_comm _ _)
  zero_add A := by
    refine Eq.trans (build_ext N _ (coeff K N A) (fun k hk => by rw [coeff_build K N _ k hk]; exact K.zero_add _)) (build_coeff K N A)
  add_neg A := build_ext N _ _ (fun k hk => by rw [coeff_build K N _ k hk]; exact K.add_neg _)
  mul_assoc A B C := build_ext N _ _ (fun k _ => by
    have sA := supp_coeff K N A
    have sB := supp_coeff K N B
    have sC := supp_coeff K N C
    have sX := fred_supp K g N hg N _ (supp_cv2 K N sA sB)
    have sY := fred_supp K g N hg N _ (supp_cv2 K N sB sC)
    have cX := fred_cong K g N hg N _ _ (supp_cv2 K N sA sB)
    have cY := fred_cong K g N hg N _ _ (supp_cv2 K N sB sC)
    have bX := coeff_build_s K N sX
    have bY := coeff_build_s K N sY
    refine fred_eq K g N hg (supp_cv2 K N (supp_coeff K N _) sC) (supp_cv2 K N sA (supp_coeff K N _)) ?_ k
    refine cong_trans K g (N + 1) (cong_pt K g (N + 1) (fun m => cv_ext K m _ _ _ _ bX (fun _ => rfl))) ?_
    refine cong_trans K g (N + 1) (cong_mul K g (N + 1) (cong_symm K g (N + 1) cX) _ sC) ?_
    refine cong_trans K g (N + 1) (cong_pt K g (N + 1) (fun m => cv_assoc K m _ _ _)) ?_
    refine cong_trans K g (N + 1) (cong_pt K g (N + 1) (fun m => cv_comm K m _ _)) ?_
    refine cong_trans K g (N + 1) (cong_mul K g (N + 1) cY _ sA) ?_
    exact cong_pt K g (N + 1) (fun m => (cv_comm K m _ _).trans (cv_ext K m _ _ _ _ (fun _ => rfl) (fun j => (bY j).symm))))
  mul_comm A B := build_ext N _ _ (fun k _ =>
    fred_eq K g N hg (supp_cv2 K N (supp_coeff K N A) (supp_coeff K N B)) (supp_cv2 K N (supp_coeff K N B) (supp_coeff K N A))
      (cong_pt K g (N + 1) (fun m => cv_comm K m _ _)) k)
  one_mul A := by
    refine Eq.trans (build_ext N _ (coeff K N A) (fun k _ => ?_)) (build_coeff K N A)
    have s1 : Supp K (dl K K.one) (N + 1) := fun i hi => by
      cases i with
      | zero => exact absurd hi (Nat.not_succ_le_zero N)
      | succ i => rfl
    have e1 := coeff_build_s K N s1
    have sP := supp_cv2 K N (supp_coeff K N (build N (dl K K.one))) (supp_coeff K N A)
    refine cong_eq K g N hg ?_ (fred_supp K g N hg N _ sP) (supp_coeff K N A) k
    refine cong_trans K g (N + 1) (cong_symm K g (N + 1) (fred_cong K g N hg N _ _ sP)) ?_
    exact cong_pt K g (N + 1) (fun m => by
      rw [cv_ext K m _ (dl K K.one) _ (coeff K N A) e1 (fun _ => rfl), cv_comm, cv_dl_r]
      generalize coeff K N A m = a; lib_ring)
  distrib A B C := build_ext N _ _ (fun k hk => by
    rw [coeff_build K N _ k hk, coeff_build K N _ k hk]
    have sA := supp_coeff K N A
    have sB := supp_coeff K N B
    have sC := supp_coeff K N C
    have sBC := supp_coeff K N (build N (fun k => K.add (coeff K N B k) (coeff K N C k)))
    have sX := fred_supp K g N hg N _ (supp_cv2 K N sA sB)
    have sY := fred_supp K g N hg N _ (supp_cv2 K N sA sC)
    have sS : Supp K (fun i => K.add (fred K g N N (cv K (coeff K N A) (coeff K N B)) i)
        (fred K g N N (cv K (coeff K N A) (coeff K N C)) i)) (N + 1) := fun i hi => by
      show K.add _ _ = K.zero
      rw [sX i hi, sY i hi]; lib_ring
    have hBC : ∀ i, coeff K N (build N (fun k => K.add (coeff K N B k) (coeff K N C k))) i = K.add (coeff K N B i) (coeff K N C i) :=
      coeff_build_s K N (fun i hi => by show K.add _ _ = K.zero; rw [sB i hi, sC i hi]; lib_ring)
    have sP := supp_cv2 K N sA sBC
    refine cong_eq K g N hg (v := fun i => K.add (fred K g N N (cv K (coeff K N A) (coeff K N B)) i)
        (fred K g N N (cv K (coeff K N A) (coeff K N C)) i)) ?_ (fred_supp K g N hg N _ sP) sS k
    refine cong_trans K g (N + 1) (cong_symm K g (N + 1) (fred_cong K g N hg N _ _ sP)) ?_
    refine cong_trans K g (N + 1) (cong_pt K g (N + 1) (fun m =>
      (cv_ext K m _ _ _ _ (fun _ => rfl) hBC).trans (cv_add_r K m _ _ _))) ?_
    exact cong_add K g (N + 1) (fred_cong K g N hg N _ _ (supp_cv2 K N sA sB)) (fred_cong K g N hg N _ _ (supp_cv2 K N sA sC)))

/-- **Products are computed by any reduction.** -/
theorem mul_char (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1)) (A B : TP R N) {f : Nat → R} (hf : Supp K f (N + 1))
    (h : Cong K g (N + 1) (cv K (coeff K N A) (coeff K N B)) f) : (qR K N g hg).mul A B = build N f :=
  build_ext N _ _ (fun k _ =>
    have sP := supp_cv2 K N (supp_coeff K N A) (supp_coeff K N B)
    cong_eq K g N hg (cong_trans K g (N + 1) (cong_symm K g (N + 1) (fred_cong K g N hg N _ _ sP)) h)
      (fred_supp K g N hg N _ sP) hf k)

theorem coeff_qmul (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1)) (A B : TP R N) (k : Nat) :
    coeff K N ((qR K N g hg).mul A B) k = fred K g N N (cv K (coeff K N A) (coeff K N B)) k :=
  coeff_build_s K N (fred_supp K g N hg N _ (supp_cv2 K N (supp_coeff K N A) (supp_coeff K N B))) k

end LibMonicQuot

#print axioms LibMonicQuot.cong_mul
#print axioms LibMonicQuot.fred_cong
#print axioms LibMonicQuot.uniq
#print axioms LibMonicQuot.cong_eq
#print axioms LibMonicQuot.qR
#print axioms LibMonicQuot.mul_char
#print axioms LibMonicQuot.coeff_qmul

#print axioms LibMonicQuot.shN_smul
#print axioms LibMonicQuot.shN_add
#print axioms LibMonicQuot.shN_zero
#print axioms LibMonicQuot.cv_zero_r
#print axioms LibMonicQuot.cv_shN
#print axioms LibMonicQuot.supp_cv
#print axioms LibMonicQuot.supp_mono
#print axioms LibMonicQuot.gm_add
#print axioms LibMonicQuot.gm_smul
#print axioms LibMonicQuot.gm_zero
#print axioms LibMonicQuot.gm_cv
#print axioms LibMonicQuot.cong_pt
#print axioms LibMonicQuot.cong_trans
#print axioms LibMonicQuot.cong_symm
#print axioms LibMonicQuot.cong_add
#print axioms LibMonicQuot.split_lu
#print axioms LibMonicQuot.supp_up
#print axioms LibMonicQuot.step_cong
#print axioms LibMonicQuot.step_supp
#print axioms LibMonicQuot.step_supp1
#print axioms LibMonicQuot.fred_supp
#print axioms LibMonicQuot.supp_coeff
#print axioms LibMonicQuot.coeff_build_s
#print axioms LibMonicQuot.supp_cv2
#print axioms LibMonicQuot.fred_eq

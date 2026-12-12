/-
  lang/CompY1 — the substitution f(y) ↦ f(y + 1) on integer polynomials (tool P1a): Horner form
  sh1 (c :: f) = c + (y + 1) sh1 f. It is additive, ℤ-linear and multiplicative coefficientwise, respects equality of
  coefficients, keeps the top coefficient and the degree, and so IrrQ (f(y + 1)) ⇒ IrrQ f for monic f.
    cf_one, cf_c, cf_y1, cf_sh         coefficients of [1]·q, [c]·q, (y + 1)·q and of sh1 (c :: f)
    cf0_add, cf0_sc, cf0_congr         coefficients of 0 :: q
    sh_add, sh_sc, sh_congr, sh_mul    the substitution is a ring map (coefficientwise)
    sh_top                             VanAbove f n ⇒ VanAbove (sh1 f) n and the top coefficient is unchanged
    monic_of_top                       VanAbove q n, q_n = 1 ⇒ Monic q
    irr_of_sh                          IrrQ (sh1 f) ⇒ IrrQ f
  Lean 4 core plus lang/ZPMod; proofs by hand, no axioms.
-/
import lang.ZPMod

namespace CompY1

open NumField ZPDeg ZPDeg2 ZPRed ZPMod

def y1 : ZP := [1, 1]

/-- f(y + 1), Horner form. -/
def sh1 : ZP → ZP
  | [] => []
  | c :: f => addZ [c] (mulZ y1 (sh1 f))

theorem cf_c (c : Int) (q : ZP) (k : Nat) : cf (mulZ [c] q) k = c * cf q k := by
  show cf (addZ (scZ c q) [0]) k = c * cf q k
  rw [cf_addZ, cf_scZ]
  cases k with
  | zero => show c * cf q 0 + 0 = c * cf q 0; lib_int
  | succ k => show c * cf q (k + 1) + cf [] k = c * cf q (k + 1); rw [cf_nil]; lib_int

theorem cf_one (q : ZP) (k : Nat) : cf (mulZ [1] q) k = cf q k := by
  rw [cf_c]; lib_int

theorem cf_y1 (q : ZP) (k : Nat) : cf (mulZ y1 q) k = cf q k + cf (0 :: q) k := by
  show cf (mulZ (1 :: [1]) q) k = _
  rw [cf_mul_cons]
  cases k with
  | zero => show 1 * cf q 0 + 0 = cf q 0 + 0; lib_int
  | succ k =>
    show 1 * cf q (k + 1) + cf (mulZ [1] q) k = cf q (k + 1) + cf q k
    rw [cf_one]; lib_int

theorem cf_sh (c : Int) (f : ZP) (k : Nat) :
    cf (sh1 (c :: f)) k = cf [c] k + (cf (sh1 f) k + cf (0 :: sh1 f) k) := by
  show cf (addZ [c] (mulZ y1 (sh1 f))) k = _
  rw [cf_addZ, cf_y1]

theorem cf0_add (p q : ZP) : ∀ k, cf (0 :: addZ p q) k = cf (0 :: p) k + cf (0 :: q) k
  | 0 => by show (0 : Int) = 0 + 0; lib_int
  | k + 1 => cf_addZ p q k

theorem cf0_sc (c : Int) (q : ZP) : ∀ k, cf (0 :: scZ c q) k = c * cf (0 :: q) k
  | 0 => by show (0 : Int) = c * 0; lib_int
  | k + 1 => cf_scZ c q k

theorem cf0_congr (p q : ZP) (h : PEq p q) : ∀ k, cf (0 :: p) k = cf (0 :: q) k
  | 0 => rfl
  | k + 1 => h k

theorem cf_c_add (x z : Int) : ∀ k, cf [x + z] k = cf [x] k + cf [z] k
  | 0 => rfl
  | k + 1 => by show cf [] k = cf [] k + cf [] k; rw [cf_nil]; lib_int

theorem cf_c_sc (c x : Int) : ∀ k, cf [c * x] k = c * cf [x] k
  | 0 => rfl
  | k + 1 => by show cf [] k = c * cf [] k; rw [cf_nil]; lib_int

theorem cf_zero_c : ∀ k, cf [(0 : Int)] k = 0
  | 0 => rfl
  | k + 1 => cf_nil k

theorem add_nil (p : ZP) (k : Nat) : cf (addZ p []) k = cf p k := by
  rw [cf_addZ, cf_nil]; lib_int

/-- **f(y + 1) is additive**. -/
theorem sh_add : ∀ a b : ZP, PEq (sh1 (addZ a b)) (addZ (sh1 a) (sh1 b))
  | [], _ => fun _ => rfl
  | x :: a, [] => fun k => (add_nil (sh1 (x :: a)) k).symm
  | x :: a, z :: b => fun k => by
    show cf (sh1 ((x + z) :: addZ a b)) k = _
    have ih := sh_add a b
    rw [cf_addZ, cf_sh, cf_sh, cf_sh, ih k, cf0_congr _ _ ih k, cf_addZ, cf0_add, cf_c_add]
    lib_int

/-- **f(y + 1) is ℤ-linear**. -/
theorem sh_sc (c : Int) : ∀ a : ZP, PEq (sh1 (scZ c a)) (scZ c (sh1 a))
  | [] => fun _ => rfl
  | x :: a => fun k => by
    show cf (sh1 ((c * x) :: scZ c a)) k = _
    have ih := sh_sc c a
    rw [cf_scZ, cf_sh, cf_sh, ih k, cf0_congr _ _ ih k, cf_scZ, cf0_sc, cf_c_sc]
    lib_int

theorem sh_zero : ∀ a : ZP, PEq a [] → PEq (sh1 a) []
  | [], _ => fun _ => rfl
  | x :: a, h => fun k => by
    have ih := sh_zero a (fun i => h (i + 1))
    have hx : x = 0 := h 0
    rw [cf_sh, ih k, cf0_congr _ _ ih k, hx, cf_zero_c, cf_nil]
    lib_int

/-- **f(y + 1) respects equality of coefficients**. -/
theorem sh_congr : ∀ a b : ZP, PEq a b → PEq (sh1 a) (sh1 b)
  | [], b, h => fun k => (sh_zero b (fun i => (h i).symm) k).symm
  | x :: a, [], h => sh_zero (x :: a) h
  | x :: a, z :: b, h => fun k => by
    have ih := sh_congr a b (fun i => h (i + 1))
    have hx : x = z := h 0
    rw [cf_sh, cf_sh, ih k, cf0_congr _ _ ih k, hx]

/-- **f(y + 1) is multiplicative**. -/
theorem sh_mul (b : ZP) : ∀ a : ZP, PEq (sh1 (mulZ a b)) (mulZ (sh1 a) (sh1 b))
  | [] => fun _ => rfl
  | x :: a => fun k => by
    show cf (sh1 (addZ (scZ x b) (0 :: mulZ a b))) k = cf (mulZ (addZ [x] (mulZ y1 (sh1 a))) (sh1 b)) k
    have ih := sh_mul b a
    rw [sh_add (scZ x b) (0 :: mulZ a b) k, cf_addZ, sh_sc x b k, cf_scZ, cf_sh, ih k, cf0_congr _ _ ih k, cf_zero_c,
      cf_mul_addZ, cf_c, mul_assoc_cf, cf_y1]
    lib_int

/-- **VanAbove f n ⇒ VanAbove (sh1 f) n, same top coefficient**. -/
theorem sh_top : ∀ (f : ZP) (n : Nat), VanAbove f n → VanAbove (sh1 f) n ∧ cf (sh1 f) n = cf f n
  | [], _, _ => ⟨fun _ => rfl, rfl⟩
  | c :: f, 0, hv => by
    have z := sh_zero f (fun i => hv i)
    refine ⟨fun i => ?_, ?_⟩
    · show cf (sh1 (c :: f)) (i + 1) = 0
      rw [cf_sh, z (i + 1), cf0_congr _ _ z (i + 1)]
      show cf [] i + (0 + cf [] i) = 0
      rw [cf_nil]; lib_int
    · show cf (sh1 (c :: f)) 0 = c
      rw [cf_sh, z 0]
      show c + (0 + 0) = c
      lib_int
  | c :: f, m + 1, hv => by
    have ih := sh_top f m (fun i => hv i)
    refine ⟨fun i => ?_, ?_⟩
    · show cf (sh1 (c :: f)) (i + (m + 1 + 1)) = 0
      rw [cf_sh]
      have e1 : cf (sh1 f) (i + (m + 1 + 1)) = 0 := by
        rw [(by lib_nat : i + (m + 1 + 1) = (i + 1) + (m + 1))]; exact ih.1 (i + 1)
      have e2 : cf (0 :: sh1 f) (i + (m + 1 + 1)) = 0 := ih.1 i
      have e3 : cf [c] (i + (m + 1 + 1)) = 0 := cf_nil (i + (m + 1))
      rw [e1, e2, e3]; lib_int
    · show cf (sh1 (c :: f)) (m + 1) = cf f m
      rw [cf_sh]
      have e1 : cf (sh1 f) (m + 1) = 0 := by
        rw [(by lib_nat : m + 1 = 0 + (m + 1))]; exact ih.1 0
      have e2 : cf (0 :: sh1 f) (m + 1) = cf f m := ih.2
      have e3 : cf [c] (m + 1) = 0 := cf_nil m
      rw [e1, e2, e3]; lib_int

/-- VanAbove q n and q_n = 1 ⇒ Monic q. -/
theorem monic_of_top (q : ZP) (n : Nat) (hv : VanAbove q n) (hc : cf q n = 1) : Monic q := by
  have hd := deg_of_top q n hv (by rw [hc]; exact fun e => zero_ne_one' e.symm)
  unfold Monic lead
  unfold degZ at hd
  cases ht : trimZ q with
  | nil =>
    have e := cf_trim q n
    rw [ht, hc] at e
    exact absurd ((cf_nil n).symm.trans e) zero_ne_one'
  | cons a t =>
    rw [ht] at hd
    have hd' : t.length = n := hd
    rw [← cf_last a t, hd']
    have e := cf_trim q n
    rw [ht] at e
    rw [e, hc]

/-- **IrrQ (f(y + 1)) ⇒ IrrQ f** for monic f. -/
theorem irr_of_sh (f : ZP) (hirr : IrrQ (sh1 f)) : IrrQ f := by
  intro g h hg hh he
  have tg := monic_top g hg
  have th := monic_top h hh
  have sg := sh_top g (degZ g) tg.1
  have sh := sh_top h (degZ h) th.1
  rw [tg.2] at sg
  rw [th.2] at sh
  have dg : degZ (sh1 g) = degZ g := deg_of_top _ _ sg.1 (by rw [sg.2]; exact fun e => zero_ne_one' e.symm)
  have dh : degZ (sh1 h) = degZ h := deg_of_top _ _ sh.1 (by rw [sh.2]; exact fun e => zero_ne_one' e.symm)
  have hp : PEq (mulZ (sh1 g) (sh1 h)) (sh1 f) := fun k =>
    (sh_mul h g k).symm.trans (sh_congr (mulZ g h) f he k)
  match hirr (sh1 g) (sh1 h) (monic_of_top _ _ sg.1 sg.2) (monic_of_top _ _ sh.1 sh.2) hp with
  | Or.inl e => exact Or.inl (dg.symm.trans e)
  | Or.inr e => exact Or.inr (dh.symm.trans e)

end CompY1

#print axioms CompY1.y1
#print axioms CompY1.sh1
#print axioms CompY1.cf_c
#print axioms CompY1.cf_one
#print axioms CompY1.cf_y1
#print axioms CompY1.cf_sh
#print axioms CompY1.cf0_add
#print axioms CompY1.cf0_sc
#print axioms CompY1.cf0_congr
#print axioms CompY1.cf_c_add
#print axioms CompY1.cf_c_sc
#print axioms CompY1.cf_zero_c
#print axioms CompY1.add_nil
#print axioms CompY1.sh_add
#print axioms CompY1.sh_sc
#print axioms CompY1.sh_zero
#print axioms CompY1.sh_congr
#print axioms CompY1.sh_mul
#print axioms CompY1.sh_top
#print axioms CompY1.monic_of_top
#print axioms CompY1.irr_of_sh

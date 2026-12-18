/-
  ym/LatList — T45C-CL1-G-e, fifth step of IrrSearch: the whole character lattice, not only the chosen subfamily.  Let
  p_0 … p_{M−1} be any polynomials and θ_0 … θ_{L−1} any test polynomials.  For an integer combination f = Σ z_j p_j
  with h(f f) = 1 the numbers y_k = h(f θ_k) satisfy y_k² ≤ h(θ_k θ_k) (Cauchy–Schwarz), and with a common denominator
  D of the finitely many rationals h(p_j θ_k) every D y_k is an integer.  So the integer vector (D y_k)_k lies in a
  fixed finite box.  No duality is used; with the duals of ym/DualFam the vector determines how f acts (ym/LatDep).
    zn, zn_add, zn_mul, zn_eq   integers as fractions over 1
    IsZ, isz_comb               integrality is kept by integer combinations
    den_clear, common_den       common denominators
    fin_choice                  finite choice of integers (induction, no axiom)
    lat_list                    **the scaled test vector of every norm-one integer combination lies in a finite box**
  Lean 4 core only, no axioms.
-/
import ym.IrrList

namespace LatList

open LibRat LibInt LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP IntBox

theorem p1 : 0 < 1 := Nat.succ_le_succ (Nat.zero_le 0)

/-- the integer z as z/1 -/
def zn (z : Int) : Q := normQ z 1 p1

theorem zn_add (a c : Int) : ratR.add (zn a) (zn c) = zn (a + c) := by
  show addQ (normQ a 1 p1) (normQ c 1 p1) = normQ (a + c) 1 p1
  rw [add_nn]
  apply (normQ_eq_iff _ _ _ _ _ _).2
  show (a * Int.ofNat 1 + c * Int.ofNat 1) * Int.ofNat 1 = (a + c) * (Int.ofNat 1 * Int.ofNat 1)
  lib_int

theorem zn_mul (a c : Int) : ratR.mul (zn a) (zn c) = zn (a * c) := by
  show mulQ (normQ a 1 p1) (normQ c 1 p1) = normQ (a * c) 1 p1
  rw [mul_nn]

theorem zn_nat (n : Nat) : zn (Int.ofNat n) = Indep.natR ratR n := by
  rw [← IrrList.cast_natR n, LibRatArch.castN_rat n]
  rfl

theorem zn_eq : ∀ z : Int, zn z = zQ z
  | .ofNat n => zn_nat n
  | .negSucc n => by
    have e : ratR.add (zn (Int.negSucc n)) (zn (Int.ofNat (n + 1))) = ratR.zero := by
      rw [zn_add]
      show normQ (Int.negSucc n + Int.ofNat (n + 1)) 1 p1 = normQ 0 1 p1
      apply (normQ_eq_iff _ _ _ _ _ _).2
      rw [show Int.negSucc n = -(Int.ofNat (n + 1)) from rfl]
      lib_int
    show zn (Int.negSucc n) = ratR.neg (Indep.natR ratR (n + 1))
    rw [← zn_nat (n + 1)]
    generalize zn (Int.negSucc n) = x at e ⊢
    generalize zn (Int.ofNat (n + 1)) = y at e ⊢
    have r : x = ratR.add (ratR.add x y) (ratR.neg y) := by lib_ring
    rw [r, e]
    lib_ring

/-- x is an integer -/
def IsZ (x : Q) : Prop := ∃ z : Int, x = zn z

theorem isz_add (x y : Q) (hx : IsZ x) (hy : IsZ y) : IsZ (ratR.add x y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨c, hc⟩ := hy
  exact ⟨a + c, by rw [ha, hc, zn_add]⟩

theorem isz_mul (x y : Q) (hx : IsZ x) (hy : IsZ y) : IsZ (ratR.mul x y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨c, hc⟩ := hy
  exact ⟨a * c, by rw [ha, hc, zn_mul]⟩

/-- D Σ z_j a_j is an integer if every D a_j is -/
theorem isz_comb (d : Q) (z : Nat → Int) (a : Nat → Q) : ∀ M : Nat, (∀ j, j < M → IsZ (ratR.mul d (a j))) →
    IsZ (ratR.mul d (ExpProdE.sumR ratR (fun j => ratR.mul (zQ (z j)) (a j)) M))
  | 0, _ => ⟨0, by
      show ratR.mul d ratR.zero = ratR.zero
      lib_ring⟩
  | M + 1, h => by
    have i1 := isz_comb d z a M (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have i2 := isz_mul _ _ ⟨z M, (zn_eq (z M)).symm⟩ (h M (Nat.lt_succ_self M))
    have i3 := isz_add _ _ i1 i2
    have e : ratR.mul d (ExpProdE.sumR ratR (fun j => ratR.mul (zQ (z j)) (a j)) (M + 1)) =
        ratR.add (ratR.mul d (ExpProdE.sumR ratR (fun j => ratR.mul (zQ (z j)) (a j)) M))
          (ratR.mul (zQ (z M)) (ratR.mul d (a M))) := by
      show ratR.mul d (ratR.add (ExpProdE.sumR ratR (fun j => ratR.mul (zQ (z j)) (a j)) M) (ratR.mul (zQ (z M)) (a M))) = _
      generalize ExpProdE.sumR ratR (fun j => ratR.mul (zQ (z j)) (a j)) M = s
      generalize zQ (z M) = u
      generalize a M = v
      lib_ring
    rw [e]
    exact i3

/-- the denominator clears x -/
theorem den_clear (x : Q) : ratR.mul (zn (Int.ofNat x.den)) x = zn x.num := by
  refine Eq.trans (congrArg (ratR.mul (zn (Int.ofNat x.den))) (self_norm x)) ?_
  show mulQ (normQ (Int.ofNat x.den) 1 p1) (normQ x.num x.den x.den_pos) = normQ x.num 1 p1
  rw [mul_nn]
  apply (normQ_eq_iff _ _ _ _ _ _).2
  show Int.ofNat x.den * x.num * Int.ofNat 1 = x.num * (Int.ofNat 1 * Int.ofNat x.den)
  lib_int

/-- a property of positive scales that survives multiplication holds for a common scale -/
theorem common_scale (P : Nat → Nat → Prop) (hl : ∀ k D E, P k D → P k (E * D)) (hr : ∀ k D E, P k D → P k (D * E))
    (hex : ∀ k, ∃ D, 0 < D ∧ P k D) : ∀ L : Nat, ∃ D, 0 < D ∧ ∀ k, k < L → P k D
  | 0 => ⟨1, p1, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | L + 1 => by
    obtain ⟨D, hD, h⟩ := common_scale P hl hr hex L
    obtain ⟨E, hE, e⟩ := hex L
    refine ⟨D * E, Nat.mul_le_mul hD hE, fun k hk => ?_⟩
    cases GSIter.lt_succ_cases k L hk with
    | inl i => rw [i]; exact hl L E D e
    | inr i => exact hr k D E (h k i)

theorem isz_l (D E : Nat) (x : Q) (h : IsZ (ratR.mul (zn (Int.ofNat D)) x)) :
    IsZ (ratR.mul (zn (Int.ofNat (E * D))) x) := by
  have i := isz_mul _ _ ⟨Int.ofNat E, rfl⟩ h
  have e : ratR.mul (zn (Int.ofNat (E * D))) x = ratR.mul (zn (Int.ofNat E)) (ratR.mul (zn (Int.ofNat D)) x) := by
    rw [show zn (Int.ofNat (E * D)) = ratR.mul (zn (Int.ofNat E)) (zn (Int.ofNat D)) from
      (zn_mul (Int.ofNat E) (Int.ofNat D)).symm]
    generalize zn (Int.ofNat E) = a
    generalize zn (Int.ofNat D) = b
    lib_ring
  rw [e]
  exact i

theorem isz_r (D E : Nat) (x : Q) (h : IsZ (ratR.mul (zn (Int.ofNat D)) x)) :
    IsZ (ratR.mul (zn (Int.ofNat (D * E))) x) := by
  have i := isz_mul _ _ ⟨Int.ofNat E, rfl⟩ h
  have e : ratR.mul (zn (Int.ofNat (D * E))) x = ratR.mul (zn (Int.ofNat E)) (ratR.mul (zn (Int.ofNat D)) x) := by
    rw [show zn (Int.ofNat (D * E)) = ratR.mul (zn (Int.ofNat D)) (zn (Int.ofNat E)) from
      (zn_mul (Int.ofNat D) (Int.ofNat E)).symm]
    generalize zn (Int.ofNat E) = a
    generalize zn (Int.ofNat D) = b
    lib_ring
  rw [e]
  exact i

/-- **a common denominator of a finite matrix of rationals** -/
theorem common_den (a : Nat → Nat → Q) (M L : Nat) :
    ∃ D, 0 < D ∧ ∀ k, k < L → ∀ j, j < M → IsZ (ratR.mul (zn (Int.ofNat D)) (a j k)) :=
  common_scale (fun k D => ∀ j, j < M → IsZ (ratR.mul (zn (Int.ofNat D)) (a j k)))
    (fun k D E h j hj => isz_l D E (a j k) (h j hj)) (fun k D E h j hj => isz_r D E (a j k) (h j hj))
    (fun k => common_scale (fun j D => IsZ (ratR.mul (zn (Int.ofNat D)) (a j k)))
      (fun j D E h => isz_l D E (a j k) h) (fun j D E h => isz_r D E (a j k) h)
      (fun j => ⟨(a j k).den, (a j k).den_pos, (a j k).num, den_clear (a j k)⟩) M) L

/-- finitely many integers chosen at once -/
theorem fin_choice (P : Nat → Int → Prop) : ∀ L : Nat, (∀ k, k < L → ∃ w, P k w) →
    ∃ w : Nat → Int, ∀ k, k < L → P k (w k)
  | 0, _ => ⟨fun _ => 0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | L + 1, h => by
    obtain ⟨w, hw⟩ := fin_choice P L (fun k hk => h k (Nat.lt_succ_of_lt hk))
    obtain ⟨x, hx⟩ := h L (Nat.lt_succ_self L)
    refine ⟨GSIter.upd w L x, fun k hk => ?_⟩
    cases GSIter.lt_succ_cases k L hk with
    | inl e => rw [e, GSIter.upd_eq]; exact hx
    | inr hl => rw [GSIter.upd_lt _ _ _ k hl]; exact hw k hl

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the scaled test vector of every norm-one integer combination lies in a fixed finite box** -/
theorem lat_list (p θ : Nat → MP) (hp : ∀ j, OnlyX G.N (p j)) (hθ : ∀ k, OnlyX G.N (θ k)) (M L : Nat) :
    ∃ D b : Nat, 0 < D ∧ ∀ z : Nat → Int,
      h (mpMul (GCharP.wsum (fun j => zQ (z j)) p M) (GCharP.wsum (fun j => zQ (z j)) p M)) = ratR.one →
      ∃ w : Nat → Int, vec w L ∈ box b L ∧ ∀ k, k < L →
        ratR.mul (zn (Int.ofNat D)) (h (mpMul (GCharP.wsum (fun j => zQ (z j)) p M) (θ k))) = zQ (w k) := by
  obtain ⟨D, hD, hd⟩ := common_den (fun j k => h (mpMul (p j) (θ k))) M L
  obtain ⟨b, hb⟩ := IrrList.common_bd (fun k => ratR.mul (ratR.mul (zn (Int.ofNat D)) (zn (Int.ofNat D)))
    (h (mpMul (θ k) (θ k)))) L
  refine ⟨D, b, hD, fun z h1 => ?_⟩
  have hf := GCharP.only_wsum G (fun j => zQ (z j)) p hp M
  have hz : ∀ k, k < L → ∃ w : Int,
      ratR.mul (zn (Int.ofNat D)) (h (mpMul (GCharP.wsum (fun j => zQ (z j)) p M) (θ k))) = zQ w := fun k hk => by
    have i := isz_comb (zn (Int.ofNat D)) z (fun j => h (mpMul (p j) (θ k))) M (hd k hk)
    rw [GSBessel.h_wsumQ G h hh (fun j => zQ (z j)) p hp (θ k) (hθ k) M]
    obtain ⟨w, hw⟩ := i
    exact ⟨w, hw.trans (zn_eq w)⟩
  obtain ⟨w, hw⟩ := fin_choice _ L hz
  refine ⟨w, mem_box b w L (fun k hk => ?_), hw⟩
  refine abs_le_of_sq (w k) b b (IrrList.le_sq b) ?_
  have c := IrrBound.h_cs G h hh _ (θ k) hf (hθ k)
  rw [h1] at c
  have s := ratPos.nn_mul _ _ (ratPos.nn_sq (zn (Int.ofNat D))) c
  have t := ratPos.nn_add _ _ (hb k hk) s
  rw [← hw k hk]
  refine nn_of_eq ?_ t
  show ratR.add (ratR.add (Indep.natR ratR b) (ratR.neg (ratR.mul (ratR.mul (zn (Int.ofNat D)) (zn (Int.ofNat D)))
    (h (mpMul (θ k) (θ k)))))) _ = _
  generalize h (mpMul (GCharP.wsum (fun j => zQ (z j)) p M) (θ k)) = y
  generalize h (mpMul (θ k) (θ k)) = t
  generalize zn (Int.ofNat D) = d
  generalize Indep.natR ratR b = x
  lib_ring

end

end LatList

#print axioms LatList.zn_add
#print axioms LatList.zn_mul
#print axioms LatList.zn_eq
#print axioms LatList.isz_comb
#print axioms LatList.den_clear
#print axioms LatList.common_den
#print axioms LatList.fin_choice
#print axioms LatList.lat_list

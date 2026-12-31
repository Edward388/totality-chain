/-
  lib/SU2Fusion.lean — T46 shared library, cycle 567 (G265): natural-coefficient character sums are closed under products (polynomial version of SU(2) fusion positivity).

  Any commutative ring, d = 1 (SU(2)), χ = SU2Char.chi t 1:
    NC x          ∃ N f, x = Σ_{k<N} castN (f k) · χ_k      (natural-coefficient character sum)
    nc_zero, nc_chi, nc_add, nc_smul    0, χ_j, sums, natural multiples
    nc_chi_chi    χ_j χ_k is NC   (SU2Char2.cg_su2; swap if k < j)
    nc_mul        NC x → NC y → NC (x·y)
  (Any-commutative-ring version of agent3 ym/Fusion.coef_prod_nn: the character polynomial itself instead of coefficient counts.)
  Lean 4 core only, no axioms.
-/
import lib.SU2Nat

namespace LibSU2Fusion
open DetChain LibRing LibSU2Char LibSU2Char2 LibSU2Nat

variable {R : Type} (K : CRing R) (t : R)

def NC (x : R) : Prop := ∃ (N : Nat) (f : Nat → Nat), x = ev K t K.one (fun k => castN K (f k)) N

/-- Truncate to 0 outside length N. -/
def cut (N : Nat) (f : Nat → Nat) : Nat → Nat := fun k => cond (Nat.blt k N) (f k) 0

theorem ev_cut_le (N : Nat) (f : Nat → Nat) : ∀ M, M ≤ N →
    ev K t K.one (fun k => castN K (cut N f k)) M = ev K t K.one (fun k => castN K (f k)) M
  | 0, _ => rfl
  | M + 1, h => by
    show K.add (ev K t K.one (fun k => castN K (cut N f k)) M) (K.mul (castN K (cut N f M)) (chi K t K.one M))
      = K.add (ev K t K.one (fun k => castN K (f k)) M) (K.mul (castN K (f M)) (chi K t K.one M))
    rw [ev_cut_le N f M (Nat.le_of_succ_le h)]
    show _ = _
    have : cut N f M = f M := by
      show cond (Nat.blt M N) (f M) 0 = f M
      rw [LibDetAlt.blt_true (Nat.lt_of_succ_le h)]; rfl
    rw [this]

theorem ev_cut_ext (N : Nat) (f : Nat → Nat) : ∀ M,
    ev K t K.one (fun k => castN K (cut N f k)) (N + M) = ev K t K.one (fun k => castN K (f k)) N
  | 0 => ev_cut_le K t N f N (Nat.le_refl N)
  | M + 1 => by
    show K.add (ev K t K.one (fun k => castN K (cut N f k)) (N + M)) (K.mul (castN K (cut N f (N + M))) (chi K t K.one (N + M))) = _
    rw [ev_cut_ext N f M]
    have : cut N f (N + M) = 0 := by
      show cond (Nat.blt (N + M) N) (f (N + M)) 0 = 0
      rw [LibDetAlt.blt_false (Nat.le_add_right N M)]; rfl
    rw [this]; show K.add _ (K.mul K.zero _) = _; generalize ev K t K.one (fun k => castN K (f k)) N = E; lib_ring

theorem ev_add (f g : Nat → R) : ∀ N, ev K t K.one (fun k => K.add (f k) (g k)) N = K.add (ev K t K.one f N) (ev K t K.one g N)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | N + 1 => by
    show K.add (ev K t K.one (fun k => K.add (f k) (g k)) N) (K.mul (K.add (f N) (g N)) (chi K t K.one N))
      = K.add (K.add (ev K t K.one f N) (K.mul (f N) (chi K t K.one N))) (K.add (ev K t K.one g N) (K.mul (g N) (chi K t K.one N)))
    rw [ev_add f g N]
    generalize ev K t K.one f N = a; generalize ev K t K.one g N = b; generalize chi K t K.one N = c; lib_ring

theorem ev_smul (c : R) (f : Nat → R) : ∀ N, ev K t K.one (fun k => K.mul c (f k)) N = K.mul c (ev K t K.one f N)
  | 0 => by show K.zero = K.mul c K.zero; lib_ring
  | N + 1 => by
    show K.add (ev K t K.one (fun k => K.mul c (f k)) N) (K.mul (K.mul c (f N)) (chi K t K.one N))
      = K.mul c (K.add (ev K t K.one f N) (K.mul (f N) (chi K t K.one N)))
    rw [ev_smul c f N]; generalize ev K t K.one f N = a; generalize chi K t K.one N = x; lib_ring

theorem nc_zero : NC K t K.zero := ⟨0, fun _ => 0, rfl⟩

theorem nc_add {x y : R} (hx : NC K t x) (hy : NC K t y) : NC K t (K.add x y) := by
  obtain ⟨N, f, rfl⟩ := hx
  obtain ⟨M, g, rfl⟩ := hy
  refine ⟨N + M, fun k => cut N f k + cut M g k, ?_⟩
  rw [ev_congr K t K.one (fun k => castN K (cut N f k + cut M g k)) (fun k => K.add (castN K (cut N f k)) (castN K (cut M g k)))
      (fun k => LibBinom.castN_add K _ _) (N + M), ev_add, ev_cut_ext K t N f M, Nat.add_comm N M, ev_cut_ext K t M g N]

theorem nc_smul (c : Nat) {x : R} (hx : NC K t x) : NC K t (K.mul (castN K c) x) := by
  obtain ⟨N, f, rfl⟩ := hx
  refine ⟨N, fun k => c * f k, ?_⟩
  rw [ev_congr K t K.one (fun k => castN K (c * f k)) (fun k => K.mul (castN K c) (castN K (f k)))
      (fun k => LibFrob.castN_mul K _ _) N, ev_smul]

/-- Representation of a single character. -/
def ind (j : Nat) : Nat → Nat := fun k => cond (Nat.beq k j) 1 0

theorem ev_ind_low (j : Nat) : ∀ M, M ≤ j → ev K t K.one (fun k => castN K (ind j k)) M = K.zero
  | 0, _ => rfl
  | M + 1, h => by
    show K.add (ev K t K.one (fun k => castN K (ind j k)) M) (K.mul (castN K (ind j M)) (chi K t K.one M)) = K.zero
    rw [ev_ind_low j M (Nat.le_of_succ_le h)]
    have : ind j M = 0 := by
      show cond (Nat.beq M j) 1 0 = 0
      rw [LibDetAlt.beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_le h))]; rfl
    rw [this]; show K.add K.zero (K.mul K.zero _) = K.zero; lib_ring

theorem nc_chi (j : Nat) : NC K t (chi K t K.one j) := by
  refine ⟨j + 1, ind j, ?_⟩
  show _ = K.add (ev K t K.one (fun k => castN K (ind j k)) j) (K.mul (castN K (ind j j)) (chi K t K.one j))
  rw [ev_ind_low K t j j (Nat.le_refl j)]
  have : ind j j = 1 := by show cond (Nat.beq j j) 1 0 = 1; rw [LibMod.beq_self]; rfl
  rw [this]; show _ = K.add K.zero (K.mul (K.add K.one K.zero) _); generalize chi K t K.one j = c; lib_ring

theorem nc_cg1 (m : Nat) : ∀ j, NC K t (cg1 K t j m)
  | 0 => nc_chi K t m
  | j + 1 => nc_add K t (nc_cg1 m j) (nc_chi K t _)

theorem nc_chi_chi (j k : Nat) : NC K t (K.mul (chi K t K.one j) (chi K t K.one k)) := by
  cases Nat.decLe j k with
  | isTrue h =>
    obtain ⟨m, rfl⟩ := LibNatSub.le_ex h
    rw [cg_su2]; exact nc_cg1 K t m j
  | isFalse h =>
    obtain ⟨m, rfl⟩ := LibNatSub.le_ex (Nat.le_of_lt (Nat.lt_of_not_le h))
    rw [show K.mul (chi K t K.one (k + m)) (chi K t K.one k) = K.mul (chi K t K.one k) (chi K t K.one (k + m)) by
      generalize chi K t K.one (k + m) = a; generalize chi K t K.one k = b; lib_ring, cg_su2]
    exact nc_cg1 K t m k

theorem nc_chi_mul (j : Nat) (g : Nat → Nat) : ∀ M, NC K t (K.mul (chi K t K.one j) (ev K t K.one (fun k => castN K (g k)) M))
  | 0 => by
    show NC K t (K.mul (chi K t K.one j) K.zero)
    rw [show K.mul (chi K t K.one j) K.zero = K.zero by lib_ring]; exact nc_zero K t
  | M + 1 => by
    show NC K t (K.mul (chi K t K.one j) (K.add (ev K t K.one (fun k => castN K (g k)) M) (K.mul (castN K (g M)) (chi K t K.one M))))
    rw [show K.mul (chi K t K.one j) (K.add (ev K t K.one (fun k => castN K (g k)) M) (K.mul (castN K (g M)) (chi K t K.one M)))
        = K.add (K.mul (chi K t K.one j) (ev K t K.one (fun k => castN K (g k)) M)) (K.mul (castN K (g M)) (K.mul (chi K t K.one j) (chi K t K.one M))) by
      generalize chi K t K.one j = a; generalize ev K t K.one (fun k => castN K (g k)) M = E
      generalize castN K (g M) = c; generalize chi K t K.one M = b; lib_ring]
    exact nc_add K t (nc_chi_mul j g M) (nc_smul K t (g M) (nc_chi_chi K t j M))

/-- **A product of natural-coefficient character sums is a natural-coefficient character sum.** -/
theorem nc_mul {x y : R} (hx : NC K t x) (hy : NC K t y) : NC K t (K.mul x y) := by
  obtain ⟨N, f, rfl⟩ := hx
  obtain ⟨M, g, rfl⟩ := hy
  induction N with
  | zero =>
    show NC K t (K.mul K.zero _)
    rw [show K.mul K.zero (ev K t K.one (fun k => castN K (g k)) M) = K.zero by lib_ring]; exact nc_zero K t
  | succ N ih =>
    show NC K t (K.mul (K.add (ev K t K.one (fun k => castN K (f k)) N) (K.mul (castN K (f N)) (chi K t K.one N))) _)
    rw [show K.mul (K.add (ev K t K.one (fun k => castN K (f k)) N) (K.mul (castN K (f N)) (chi K t K.one N))) (ev K t K.one (fun k => castN K (g k)) M)
        = K.add (K.mul (ev K t K.one (fun k => castN K (f k)) N) (ev K t K.one (fun k => castN K (g k)) M))
            (K.mul (castN K (f N)) (K.mul (chi K t K.one N) (ev K t K.one (fun k => castN K (g k)) M))) by
      generalize ev K t K.one (fun k => castN K (f k)) N = a; generalize castN K (f N) = c
      generalize chi K t K.one N = b; generalize ev K t K.one (fun k => castN K (g k)) M = E; lib_ring]
    exact nc_add K t ih (nc_smul K t (f N) (nc_chi_mul K t N g M))

end LibSU2Fusion

#print axioms LibSU2Fusion.nc_add
#print axioms LibSU2Fusion.nc_chi
#print axioms LibSU2Fusion.nc_chi_chi
#print axioms LibSU2Fusion.nc_mul

#print axioms LibSU2Fusion.ev_cut_le
#print axioms LibSU2Fusion.ev_cut_ext
#print axioms LibSU2Fusion.ev_add
#print axioms LibSU2Fusion.ev_smul
#print axioms LibSU2Fusion.nc_zero
#print axioms LibSU2Fusion.nc_smul
#print axioms LibSU2Fusion.ev_ind_low
#print axioms LibSU2Fusion.nc_cg1
#print axioms LibSU2Fusion.nc_chi_mul

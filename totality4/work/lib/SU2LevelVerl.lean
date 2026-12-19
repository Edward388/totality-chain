/-
  lib/SU2LevelVerl.lean — T46 shared library: the Verlinde formula for SU(2) at level k, with the integers on the right
  defined by fusion chains (lib/SU2LevelSurf). q is a primitive N-th root of unity, N = 2k + 4, q q' = 1, in a domain,
  t_j = q^j + q'^j, s_a(j) = (q^j)^(a+1) − (q'^j)^(a+1), om_j = Σ_(a≤k) chi_a(t_j)^2.
    inv_ev         Σ_(j<N) s_c s_0 ev_j(f) = −2N f(c)                                        (c ≤ k, any f)
    verl_surf      Σ_(j<N) s_c s_0 om_j^g Π chi_(l)(t_j) = −2N Sf k g l c                    (c ≤ k, entries of l ≤ k)
    verl_genus     Σ_(j<N) s_0^2 om_j^g = −2N Zg k g
    verl_fus       Σ_(j<N) s_c s_i chi_h(t_j) = −2N fus k i h c
    verl_dim       Σ_(j<N) s_0^2 om_j^2 = −2N C(k + 3, 3)
    om_val         s_0(j) = 0  or  s_0(j)^2 om_j = −2(k + 2)
    om_pow         s_0(j) = 0  or  s_0(j)^(2g) om_j^g = (−2(k + 2))^g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelSurf
import lib.SU2LevelSpec

namespace LibSU2LevelVerl
open DetChain LibRing LibCharOrth LibSU2SMatrix LibSU2VerlindeInv LibSU2VerlindeGen LibSU2VerlindeTrunc LibSU2Walks
  LibSU2WalkSpec LibSU2LevelSpec LibSU2LevelCG LibSU2LevelRing LibSU2LevelChain LibSU2LevelHandle LibSU2LevelSurf

variable {R : Type} (K : CRing R)

/-- **Inversion: a label function is recovered from its values at the t_j.** -/
theorem inv_ev (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (f : Nat → Nat) (c : Nat) (hc : c ≤ k) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (ev K (tp K q q' j) k f))) N
      = K.mul (castN K (f c)) (K.neg (K.add (castN K N) (castN K N))) := by
  refine (walk_swap K q q' (fun n => castN K (f n)) c (k + 1) N).trans ?_
  rw [single K _ _ c (k + 1) (fun n hn hne => T_ne K q q' N k hNk hP hK hq hN n c (Nat.le_of_lt_succ hn) hc hne)
      (Nat.lt_succ_of_le hc),
    T_eq K q q' N k hNk hP hK hq hN c hc]

/-- Either s_0(j) = 0 or chi_(k+1)(t_j) = 0. -/
theorem split (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (k : Nat) (hN : pw K q (k + k + 4) = K.one) (j : Nat) :
    sv K q q' 0 j = K.zero ∨ LibSU2Char.chi K (tp K q q' j) K.one (k + 1) = K.zero :=
  hK _ _ (show K.mul (sv K q q' 0 j) (ch K q q' (k + 1) j) = K.zero by rw [s0_chi K q q' hq, s_k1 K q q' hq k hN j])

/-- **Verlinde formula, genus g with marked points.** -/
theorem verl_surf (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (g : Nat) (l : List Nat) (hl : Bd k l)
    (c : Nat) (hc : c ≤ k) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j) (K.mul (pw K (om K (tp K q q' j) k) g) (prodC K (tp K q q' j) l)))) N
      = K.mul (castN K (Sf k g l c)) (K.neg (K.add (castN K N) (castN K N))) := by
  rw [← inv_ev K hK q q' hq N k hNk hP hN (Sf k g l) c hc]
  refine sS_congr K _ _ (fun j => ?_) N
  match split K hK q q' hq k (by rw [← hNk]; exact hN) j with
  | Or.inl h0 =>
    rw [h0]; generalize K.mul (pw K (om K (tp K q q' j) k) g) (prodC K (tp K q q' j) l) = x
    generalize ev K (tp K q q' j) k (Sf k g l) = y; generalize sv K q q' c j = z; lib_ring
  | Or.inr h1 => rw [ev_sf K (tp K q q' j) k h1 g l hl]

/-- **Verlinde formula for the closed surface of genus g.** -/
theorem verl_genus (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (g : Nat) :
    sS K (fun j => K.mul (K.mul (sv K q q' 0 j) (sv K q q' 0 j)) (pw K (om K (tp K q q' j) k) g)) N
      = K.mul (castN K (Zg k g)) (K.neg (K.add (castN K N) (castN K N))) := by
  rw [← Sf_genus k g, ← verl_surf K hK q q' hq N k hNk hP hN g [] trivial 0 (Nat.zero_le k)]
  refine sS_congr K _ _ (fun j => ?_) N
  show _ = K.mul _ (K.mul _ (K.mul _ K.one))
  generalize sv K q q' 0 j = x; generalize pw K (om K (tp K q q' j) k) g = y; lib_ring

/-- **Genus 2: the dimension is C(k + 3, 3).** -/
theorem verl_dim (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) :
    sS K (fun j => K.mul (K.mul (sv K q q' 0 j) (sv K q q' 0 j)) (pw K (om K (tp K q q' j) k) 2)) N
      = K.mul (castN K (LibBinom.C (k + 3) 3)) (K.neg (K.add (castN K N) (castN K N))) := by
  rw [verl_genus K hK q q' hq N k hNk hP hN 2, genus_two]

/-- **Verlinde formula for the fusion coefficients.** -/
theorem verl_fus (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (i h c : Nat) (hi : i ≤ k) (hh : h ≤ k) (hc : c ≤ k) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' i j) (ch K q q' h j))) N
      = K.mul (castN K (fus k i h c)) (K.neg (K.add (castN K N) (castN K N))) := by
  rw [← inv_ev K hK q q' hq N k hNk hP hN (fus k i h) c hc]
  refine sS_congr K _ _ (fun j => ?_) N
  rw [← s0_chi K q q' hq i j]
  match split K hK q q' hq k (by rw [← hNk]; exact hN) j with
  | Or.inl h0 =>
    rw [h0]; generalize ch K q q' i j = x; generalize ch K q q' h j = w
    generalize ev K (tp K q q' j) k (fus k i h) = y; generalize sv K q q' c j = z; lib_ring
  | Or.inr h1 =>
    have e : K.mul (ch K q q' i j) (ch K q q' h j) = ev K (tp K q q' j) k (fus k i h) :=
      (chi_fus K (tp K q q' j) k i hi h1 h hh).1
    rw [← e]; generalize ch K q q' i j = x; generalize ch K q q' h j = w
    generalize sv K q q' 0 j = y; generalize sv K q q' c j = z; lib_ring

/-- **The eigenvalue of the handle: s_0(j)^2 om_j = −2(k + 2).** -/
theorem om_val (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (k : Nat) (hN : pw K q (k + k + 4) = K.one) (j : Nat) :
    sv K q q' 0 j = K.zero ∨
      K.mul (K.mul (sv K q q' 0 j) (sv K q q' 0 j)) (om K (tp K q q' j) k) = K.neg (castN K (2 * (k + 2))) := by
  match split K hK q q' hq k hN j, sq_rows_val K hK q q' hq k hN j with
  | Or.inl h0, _ => exact Or.inl h0
  | _, Or.inl h0 => exact Or.inl h0
  | Or.inr h1, Or.inr e =>
    refine Or.inr ?_
    rw [← e, om_sq K (tp K q q' j) k h1, ← sS_mul_left]
    unfold rows
    exact sS_congr K _ _ (fun a => by
      rw [← s0_chi K q q' hq a j]
      show K.mul _ (K.mul (ch K q q' a j) (ch K q q' a j)) = _
      generalize ch K q q' a j = x; generalize sv K q q' 0 j = y; lib_ring) _

theorem pw_mul (a b : R) : ∀ g, pw K (K.mul a b) g = K.mul (pw K a g) (pw K b g)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | g + 1 => by
    show K.mul (pw K (K.mul a b) g) (K.mul a b) = K.mul (K.mul (pw K a g) a) (K.mul (pw K b g) b)
    rw [pw_mul a b g]; generalize pw K a g = x; generalize pw K b g = y; lib_ring

/-- **Powers of the eigenvalue without division.** -/
theorem om_pow (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (k : Nat) (hN : pw K q (k + k + 4) = K.one) (g j : Nat) :
    sv K q q' 0 j = K.zero ∨
      K.mul (pw K (K.mul (sv K q q' 0 j) (sv K q q' 0 j)) g) (pw K (om K (tp K q q' j) k) g) = pw K (K.neg (castN K (2 * (k + 2)))) g := by
  match om_val K hK q q' hq k hN j with
  | Or.inl h0 => exact Or.inl h0
  | Or.inr e => exact Or.inr (by rw [← pw_mul, e])

end LibSU2LevelVerl

#print axioms LibSU2LevelVerl.inv_ev
#print axioms LibSU2LevelVerl.split
#print axioms LibSU2LevelVerl.verl_surf
#print axioms LibSU2LevelVerl.verl_genus
#print axioms LibSU2LevelVerl.verl_dim
#print axioms LibSU2LevelVerl.verl_fus
#print axioms LibSU2LevelVerl.om_val
#print axioms LibSU2LevelVerl.pw_mul
#print axioms LibSU2LevelVerl.om_pow

/-
  lib/CharCount.lean — T46 shared library, cycle 343 (G18): counting d-th roots with characters.

  finite field data (q − 1 = n + 1 = d·e), generator g, ζ of order d (integral domain L):
    count_pow      a = y₀^d ≠ 0 ⇒ #{x : x^d = a} = d          (RootsCount via x ↦ x y₀⁻¹)
    count_nonpow   a not a d-th power ⇒ #{x : x^d = a} = 0
    dvd_of_pow     a^e = 1 ⇒ d ∣ log a;   pow_of_dvd  d ∣ log a ⇒ ∃ y, y^d = a
    gS_one         Σ_{j<k} 1 = k
    char_count     a ≠ 0:  #{x : x^d = a} = Σ_{j<d} χ^j(a)     (χ = ζ^log, CharOrth.gS)
  Lean 4 core only, no axioms.
-/
import lib.CharFF
import lib.RootsCount
import lib.DetScale
import lib.QuadCharFF

namespace LibCharCount
open DetChain LibRing LibSum LibSemi LibDist LibPoly LibLegSum LibOrd LibDLog LibCharOrth

variable {R : Type} [DecidableEq R] (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els)
  (hall : ∀ x, x ∈ els) (n : Nat) (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)

include hK h10 hd hall hlen hfer in
/-- **a = y₀^d ⇒ #{x : x^d = a} = d.** -/
theorem count_pow (d' e' : Nat) (hde : n + 1 = (e' + 1) * (d' + 1)) (y0 : R) (hy0 : y0 ≠ K.zero) :
    (filt (fun x => decide (pw K x (d' + 1) = pw K y0 (d' + 1))) els).length = d' + 1 := by
  let yi := pw K y0 n
  have hinv : K.mul y0 yi = K.one := by
    rw [← hfer y0 hy0]; show K.mul y0 (pw K y0 n) = K.mul (pw K y0 n) y0; exact K.mul_comm _ _
  have hyi : yi ≠ K.zero := fun e => h10 (by rw [← hinv, e]; lib_ring)
  let f : R → R := fun x => K.mul x yi
  have hpf : ∀ x, pw K (f x) (d' + 1) = K.mul (pw K x (d' + 1)) (pw K yi (d' + 1)) := fun x => LibCentralBinom2.pw_mul K x yi (d' + 1)
  have h1y : K.mul (pw K y0 (d' + 1)) (pw K yi (d' + 1)) = K.one := by
    rw [← LibCentralBinom2.pw_mul, hinv]
    induction (d' + 1) with
    | zero => rfl
    | succ k ih => show K.mul (pw K K.one k) K.one = K.one; rw [ih]; lib_ring
  refine Eq.trans ?_ (LibRootsCount.roots_count K hK h10 els hd hall n hlen hfer e' d' hde)
  refine Eq.trans (LibEulerFF.len_map f _).symm ?_
  apply LibQuadCharFF.len_eq_of
  · exact LibChoices.dist_map' f _ (dist_filt _ hd) (fun x x' _ _ e =>
      LibNoZD.mul_cancel K hK yi x x' hyi (by show K.mul yi x = K.mul yi x'; rw [K.mul_comm yi x, K.mul_comm yi x']; exact e))
  · exact dist_filt _ hd
  · intro w hw
    obtain ⟨x, hx, ex⟩ := LibEulerFF.mem_map_inv f hw
    have hx2 := of_decide_eq_true (mem_filt hx).2
    refine filt_mem (hall w) (decide_eq_true ?_)
    rw [← ex, hpf, hx2, h1y]
  · intro w hw
    have hw2 := of_decide_eq_true (mem_filt hw).2
    have : w = f (K.mul w y0) := by
      show w = K.mul (K.mul w y0) yi
      rw [K.mul_assoc, hinv]; lib_ring
    rw [this]
    refine LibFFInst.mem_map_of f (filt_mem (hall _) (decide_eq_true ?_))
    rw [LibCentralBinom2.pw_mul, hw2]; lib_ring

omit [DecidableEq R] in
theorem filt_nil {p : R → Bool} : ∀ (l : List R), (∀ x, x ∈ l → p x = false) → (filt p l).length = 0
  | [], _ => rfl
  | a :: l, h => by
    show (cond (p a) (a :: filt p l) (filt p l)).length = 0
    rw [h a (.head _)]; exact filt_nil l (fun x hx => h x (.tail _ hx))

theorem count_nonpow (d : Nat) (a : R) (h : ∀ y, pw K y d ≠ a) :
    (filt (fun x => decide (pw K x d = a)) els).length = 0 :=
  filt_nil els (fun x _ => decide_eq_false (h x))

omit [DecidableEq R] in
theorem gS_one {L : Type} (K' : CRing L) : ∀ k, gS K' K'.one k = castN K' k
  | 0 => rfl
  | k + 1 => by
    show K'.add (pw K' K'.one k) (gS K' K'.one k) = K'.add K'.one (castN K' k)
    rw [gS_one K' k]
    have : pw K' K'.one k = K'.one := by
      induction k with
      | zero => rfl
      | succ j ih => show K'.mul (pw K' K'.one j) K'.one = K'.one; rw [ih]; lib_ring
    rw [this]

variable {g : R} (ho : IsOrd (toSemi K) g (n + 1))

include hK h10 hd hall hlen ho in
theorem log_spec (a : R) (ha : a ≠ K.zero) : pw K g (dlog K g (n + 1) a) = a ∧ dlog K g (n + 1) a < n + 1 := by
  have hg := LibPrimRoot.ne_zero_of_ord K ho h10
  obtain ⟨j, hj, ej⟩ := LibPrimGen.gen_all K hK hg ho (LibCharFF.nzL K els) (LibCharFF.nz_len K hd hall hlen)
    (LibCharFF.nz_mem K hall) a ha
  exact dlog_spec K g (n + 1) a ⟨j, hj, ej⟩

include hK h10 hd hall hlen ho in
/-- a^e = 1 ⇒ d ∣ log a. -/
theorem dvd_of_pow (d' e' : Nat) (hde : n + 1 = (e' + 1) * (d' + 1)) (a : R) (ha : a ≠ K.zero)
    (h1 : pw K a (e' + 1) = K.one) : (d' + 1) ∣ dlog K g (n + 1) a := by
  have hs := (log_spec K hK h10 els hd hall n hlen ho a ha).1
  have : LibSemi.pw (toSemi K) g (dlog K g (n + 1) a * (e' + 1)) = K.one := by
    rw [LibCharFF.pw_eq' K, LibEuler.pw_mul_r, hs]; exact h1
  obtain ⟨k, hk⟩ := (ord_dvd (toSemi K) ho _).mp this
  refine ⟨k, Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ e') ?_⟩
  rw [hk, hde]; lib_nat

include hK h10 hd hall hlen ho in
/-- d ∣ log a ⇒ a is a d-th power. -/
theorem pow_of_dvd (d' : Nat) (a : R) (ha : a ≠ K.zero) (hdv : (d' + 1) ∣ dlog K g (n + 1) a) :
    ∃ y, LibRing.pw K y (d' + 1) = a := by
  obtain ⟨t, ht⟩ := hdv
  refine ⟨LibRing.pw K g t, ?_⟩
  rw [← LibEuler.pw_mul_r, Nat.mul_comm, ← ht]
  exact (log_spec K hK h10 els hd hall n hlen ho a ha).1

include hK h10 hd hall hlen hfer ho in
/-- **#{x : x^d = a} = Σ_{j<d} χ^j(a)** (a ≠ 0, χ = ζ^log, ζ of order d). -/
theorem char_count {L : Type} (K' : CRing L) (hK' : NoZD K') (d' e' : Nat) (hde : n + 1 = (e' + 1) * (d' + 1))
    (ζ : L) (hz : IsOrd (toSemi K') ζ (d' + 1)) (a : R) (ha : a ≠ K.zero) :
    castN K' (filt (fun x => decide (LibRing.pw K x (d' + 1) = a)) els).length = gS K' (chi K K' g (n + 1) ζ a) (d' + 1) := by
  have hde' : n + 1 = (d' + 1) * (e' + 1) := by rw [hde, Nat.mul_comm]
  have pz : ∀ y : R, LibRing.pw K y (d' + 1) = a → y ≠ K.zero := fun y hy e => ha (by
    rw [← hy, e]; show K.mul (LibRing.pw K K.zero d') K.zero = K.zero; lib_ring)
  have hzd : LibRing.pw K' ζ (d' + 1) = K'.one := (LibCharFF.pw_eq' K' ζ (d' + 1)).symm.trans hz.2.1
  unfold chi
  by_cases h1 : LibRing.pw K a (e' + 1) = K.one
  · have hdv := dvd_of_pow K hK h10 els hd hall n hlen ho d' e' hde a ha h1
    obtain ⟨y0, hy0⟩ := pow_of_dvd K hK h10 els hd hall n hlen ho d' a ha hdv
    have hc := count_pow K hK h10 els hd hall n hlen hfer d' e' hde y0 (pz y0 hy0)
    rw [hy0] at hc
    rw [hc]
    have hz1 : LibRing.pw K' ζ (dlog K g (n + 1) a) = K'.one :=
      (LibCharFF.pw_eq' K' ζ _).symm.trans ((ord_dvd (toSemi K') hz _).mpr hdv)
    rw [hz1, gS_one]
  · have hnp : ∀ y, LibRing.pw K y (d' + 1) ≠ a := fun y hy => h1 (by
      rw [← hy]; exact LibPowRes.pow_res_conv K n hfer (d' + 1) (e' + 1) hde' y (pz y hy))
    rw [count_nonpow K els (d' + 1) a hnp]
    refine (gS_zero K' hK' _ (d' + 1) ?_ ?_).symm
    · rw [LibCharFF.pw_swap K' ζ (dlog K g (n + 1) a) (d' + 1), hzd]
      exact (LibCharFF.pw_swap K' K'.one 0 _).trans rfl
    · intro e
      have hdv := (ord_dvd (toSemi K') hz _).mp ((LibCharFF.pw_eq' K' ζ _).trans e)
      obtain ⟨y, hy⟩ := pow_of_dvd K hK h10 els hd hall n hlen ho d' a ha hdv
      exact hnp y hy

end LibCharCount
#print axioms LibCharCount.count_pow
#print axioms LibCharCount.dvd_of_pow
#print axioms LibCharCount.pow_of_dvd
#print axioms LibCharCount.char_count

#print axioms LibCharCount.filt_nil
#print axioms LibCharCount.count_nonpow
#print axioms LibCharCount.gS_one
#print axioms LibCharCount.log_spec

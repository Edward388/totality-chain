/-
  lib/SU2LevelMigdal.lean — T46 shared library: the weighted sums of genus g with n marked points of lib/SU2LevelArea as
  sums over the spectrum, of the shape Σ_j S_0j^(2 - 2g) (value of f at t_j)^n. q is a primitive N-th root of unity, N = 2k + 4, q q' = 1, in a
  domain, t_j = q^j + q'^j, s_a(j) = (q^j)^(a+1) − (q'^j)^(a+1), ev f (t) = Σ_(a≤k) f(a) chi_a(t), om_j = Σ_(a≤k) chi_a(t_j)^2.
    ev_mp          ev (Mp k f n i) = (ev f)^n chi_i                        (chi_(k+1)(t) = 0)
    ev_hf          ev (Hf k f g n) = om^g (ev f)^n
    migdal_bd      Σ_(j<N) s_c s_0 om_j^g (ev f (t_j))^n = −2N Hf k f g n c      (c ≤ k)
    migdal         Σ_(j<N) s_0^2 om_j^g (ev f (t_j))^n = −2N Wg k f g n
    migdal_sphere, migdal_torus    genus 0:  Σ s_0^2 (ev f)^n;  genus 1:  Σ s_0^2 om_j (ev f)^n
    migdal_mul     the sums for g, n and h, m glue:  Σ_(x≤k) Hf k f g n x * Hf k f h m x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelArea
import lib.SU2LevelVerl

namespace LibSU2LevelMigdal
open DetChain LibRing LibCharOrth LibSU2SMatrix LibSU2VerlindeInv LibSU2VerlindeGen LibSU2VerlindeTrunc LibSU2Walks
  LibSU2WalkSpec LibSU2LevelSpec LibSU2LevelCG LibSU2LevelRing LibSU2LevelChain LibSU2LevelHandle LibSU2LevelSurf
  LibSU2LevelVerl LibSU2LevelArea

variable {R : Type} (K : CRing R)

/-- **The transfer matrix of f acts on the characters by ev f.** -/
theorem ev_mp (t : R) (k : Nat) (hz : LibSU2Char.chi K t K.one (k + 1) = K.zero) (f : Nat → Nat) : ∀ n i, i ≤ k →
    ev K t k (Mp k f n i) = K.mul (pw K (ev K t k f) n) (LibSU2Char.chi K t K.one i)
  | 0, i, hi => ev_hp K t k hz 0 i hi
  | n + 1, i, hi => by
    refine (ev_comb K t k (Mu k f i) (Mp k f n) (k + 1)).trans ?_
    rw [sS_congr_lt K _ (fun m => K.mul (pw K (ev K t k f) n) (K.mul (castN K (Mu k f i m)) (LibSU2Char.chi K t K.one m))) (k + 1)
      (fun m hm => by
        rw [ev_mp t k hz f n m (Nat.le_of_lt_succ hm)]
        generalize castN K (Mu k f i m) = x; generalize pw K (ev K t k f) n = y
        generalize LibSU2Char.chi K t K.one m = z; lib_ring),
      LibSU2WalkSpec.sS_mul_left]
    have e : sS K (fun m => K.mul (castN K (Mu k f i m)) (LibSU2Char.chi K t K.one m)) (k + 1) = _ := ev_mu K t k hz f i hi
    rw [e]
    show _ = K.mul (K.mul (pw K (ev K t k f) n) (ev K t k f)) (LibSU2Char.chi K t K.one i)
    generalize pw K (ev K t k f) n = z; generalize ev K t k f = x; generalize LibSU2Char.chi K t K.one i = y; lib_ring

/-- **Genus g and n weighted points with one boundary circle.** -/
theorem ev_hf (t : R) (k : Nat) (hz : LibSU2Char.chi K t K.one (k + 1) = K.zero) (f : Nat → Nat) (g n : Nat) :
    ev K t k (Hf k f g n) = K.mul (pw K (om K t k) g) (pw K (ev K t k f) n) := by
  refine (ev_comb K t k (Hp k g 0) (Mp k f n) (k + 1)).trans ?_
  rw [sS_congr_lt K _ (fun m => K.mul (pw K (ev K t k f) n) (K.mul (castN K (Hp k g 0 m)) (LibSU2Char.chi K t K.one m))) (k + 1)
    (fun m hm => by
      rw [ev_mp K t k hz f n m (Nat.le_of_lt_succ hm)]
      generalize castN K (Hp k g 0 m) = x; generalize pw K (ev K t k f) n = y
      generalize LibSU2Char.chi K t K.one m = z; lib_ring),
    LibSU2WalkSpec.sS_mul_left]
  have e : sS K (fun m => K.mul (castN K (Hp k g 0 m)) (LibSU2Char.chi K t K.one m)) (k + 1) = _ := ev_hp K t k hz g 0 (Nat.zero_le k)
  rw [e, show LibSU2Char.chi K t K.one 0 = K.one from rfl]; generalize pw K (om K t k) g = x; generalize pw K (ev K t k f) n = y; lib_ring

/-- **Spectral formula with one boundary circle labelled c.** -/
theorem migdal_bd (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (f : Nat → Nat) (g n c : Nat) (hc : c ≤ k) :
    sS K (fun j => K.mul (sv K q q' c j) (K.mul (sv K q q' 0 j)
        (K.mul (pw K (om K (tp K q q' j) k) g) (pw K (ev K (tp K q q' j) k f) n)))) N
      = K.mul (castN K (Hf k f g n c)) (K.neg (K.add (castN K N) (castN K N))) := by
  rw [← inv_ev K hK q q' hq N k hNk hP hN (Hf k f g n) c hc]
  refine sS_congr K _ _ (fun j => ?_) N
  match split K hK q q' hq k (by rw [← hNk]; exact hN) j with
  | Or.inl h0 =>
    rw [h0]; generalize K.mul (pw K (om K (tp K q q' j) k) g) (pw K (ev K (tp K q q' j) k f) n) = x
    generalize ev K (tp K q q' j) k (Hf k f g n) = y; generalize sv K q q' c j = z; lib_ring
  | Or.inr h1 => rw [ev_hf K (tp K q q' j) k h1 f g n]

/-- **Spectral formula for the closed surface of genus g with n weighted points.** -/
theorem migdal (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (f : Nat → Nat) (g n : Nat) :
    sS K (fun j => K.mul (K.mul (sv K q q' 0 j) (sv K q q' 0 j))
        (K.mul (pw K (om K (tp K q q' j) k) g) (pw K (ev K (tp K q q' j) k f) n))) N
      = K.mul (castN K (Wg k f g n)) (K.neg (K.add (castN K N) (castN K N))) := by
  refine Eq.trans ?_ (migdal_bd K hK q q' hq N k hNk hP hN f g n 0 (Nat.zero_le k))
  exact sS_congr K _ _ (fun j => by
    generalize K.mul (pw K (om K (tp K q q' j) k) g) (pw K (ev K (tp K q q' j) k f) n) = x
    generalize sv K q q' 0 j = y; lib_ring) N

theorem migdal_sphere (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (f : Nat → Nat) (n : Nat) :
    sS K (fun j => K.mul (K.mul (sv K q q' 0 j) (sv K q q' 0 j)) (pw K (ev K (tp K q q' j) k f) n)) N
      = K.mul (castN K (Wg k f 0 n)) (K.neg (K.add (castN K N) (castN K N))) := by
  refine Eq.trans ?_ (migdal K hK q q' hq N k hNk hP hN f 0 n)
  exact sS_congr K _ _ (fun j => by
    show _ = K.mul _ (K.mul K.one _)
    generalize pw K (ev K (tp K q q' j) k f) n = x; generalize sv K q q' 0 j = y; lib_ring) N

theorem migdal_torus (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (f : Nat → Nat) (n : Nat) :
    sS K (fun j => K.mul (K.mul (sv K q q' 0 j) (sv K q q' 0 j)) (K.mul (om K (tp K q q' j) k) (pw K (ev K (tp K q q' j) k f) n))) N
      = K.mul (castN K (Wg k f 1 n)) (K.neg (K.add (castN K N) (castN K N))) := by
  refine Eq.trans ?_ (migdal K hK q q' hq N k hNk hP hN f 1 n)
  exact sS_congr K _ _ (fun j => by
    show _ = K.mul _ (K.mul (K.mul K.one _) _)
    generalize pw K (ev K (tp K q q' j) k f) n = x; generalize sv K q q' 0 j = y
    generalize om K (tp K q q' j) k = z; lib_ring) N

/-- **Gluing two spectral sums.** -/
theorem migdal_mul (hK : NoZD K) (q q' : R) (hq : K.mul q q' = K.one) (N k : Nat) (hNk : N = k + k + 4)
    (hP : ∀ e, e + 1 < N → pw K q (e + 1) ≠ K.one) (hN : pw K q N = K.one) (f : Nat → Nat) (g h n m : Nat) :
    sS K (fun j => K.mul (K.mul (sv K q q' 0 j) (sv K q q' 0 j))
        (K.mul (pw K (om K (tp K q q' j) k) (g + h)) (pw K (ev K (tp K q q' j) k f) (n + m)))) N
      = K.mul (castN K (LibSU2WalkImages.sN (fun x => Hf k f g n x * Hf k f h m x) (k + 1))) (K.neg (K.add (castN K N) (castN K N))) := by
  rw [migdal K hK q q' hq N k hNk hP hN f (g + h) (n + m), Wg_glue]

end LibSU2LevelMigdal

#print axioms LibSU2LevelMigdal.ev_mp
#print axioms LibSU2LevelMigdal.ev_hf
#print axioms LibSU2LevelMigdal.migdal_bd
#print axioms LibSU2LevelMigdal.migdal
#print axioms LibSU2LevelMigdal.migdal_sphere
#print axioms LibSU2LevelMigdal.migdal_torus
#print axioms LibSU2LevelMigdal.migdal_mul

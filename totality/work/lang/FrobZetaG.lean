/-
  lang/FrobZetaG — LGL Shimura step E9 (any genus: the point counts satisfy a linear recurrence, i.e. the zeta function
  is rational). For a list of Frobenius roots α_1, …, α_m (m = 2g for a curve of genus g) and
      N_n = 1 + q^n − Σ_i α_i^n                                                                  (nL)
  the composite of the shift operators (S − 1)(S − q)(S − α_1) ⋯ (S − α_m) of lang/FrobZeta2 kills N:
      appL (1 :: q :: α) N = 0                                                                  (zeta_recG)
  because (S − r_1) ⋯ (S − r_k) acts on x^n by Π (x − r_i), which vanishes when x is one of the r_i (prod_mem, kill_pw),
  and the composite is additive and R-linear (appL_add, appL_cmul, appL_zero). This generalises lang/FrobZeta2
  (genus 2) and lang/ZetaQuartic (genus 1) to every genus.
    psL, nL, z1–z7, one_mul', prod_mem, appL_zero, appL_cmul, kill_pw, kill_ps, nL_split, zeta_recG
  Lean 4 core plus lang/FrobZeta2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobZeta2

namespace FrobZetaG

open DetChain LibRing FrobZeta2

section
variable {R : Type} (K : CRing R)

/-- Σ_i α_i^n. -/
def psL : List R → Nat → R
  | [], _ => K.zero
  | a :: t, n => K.add (FrobPow4.pw K a n) (psL t n)

/-- N_n = 1 + q^n − Σ_i α_i^n. -/
def nL (q : R) (as : List R) (n : Nat) : R :=
  K.add (K.add (FrobPow4.pw K K.one n) (FrobPow4.pw K q n)) (K.neg (psL K as n))

theorem z1 (x c : R) : K.mul (K.add x (K.neg x)) c = K.zero := by lib_ring
theorem z2 (y : R) : K.mul y K.zero = K.zero := by lib_ring

theorem prod_mem (x : R) : ∀ rs : List R, x ∈ rs → prodL K x rs = K.zero
  | [], h => nomatch h
  | r :: rs, h => by
    cases h with
    | head => exact z1 K x (prodL K x rs)
    | tail _ h' =>
      show K.mul (K.add x (K.neg r)) (prodL K x rs) = K.zero
      rw [prod_mem x rs h']
      exact z2 K _

theorem z3 (r : R) : K.add K.zero (K.neg (K.mul r K.zero)) = K.zero := by lib_ring

theorem appL_zero : ∀ (rs : List R) (n : Nat), appL K rs (fun _ => K.zero) n = K.zero
  | [], _ => rfl
  | r :: rs, n => by
    show K.add (appL K rs (fun _ => K.zero) (n + 1)) (K.neg (K.mul r (appL K rs (fun _ => K.zero) n))) = K.zero
    rw [appL_zero rs (n + 1), appL_zero rs n]
    exact z3 K r

theorem z4 (c u v r : R) : K.add (K.mul c u) (K.neg (K.mul r (K.mul c v))) = K.mul c (K.add u (K.neg (K.mul r v))) := by
  lib_ring

theorem appL_cmul (c : R) : ∀ (rs : List R) (f : Nat → R) (n : Nat),
    appL K rs (fun m => K.mul c (f m)) n = K.mul c (appL K rs f n)
  | [], _, _ => rfl
  | r :: rs, f, n => by
    show K.add (appL K rs (fun m => K.mul c (f m)) (n + 1)) (K.neg (K.mul r (appL K rs (fun m => K.mul c (f m)) n)))
      = K.mul c (K.add (appL K rs f (n + 1)) (K.neg (K.mul r (appL K rs f n))))
    rw [appL_cmul c rs f (n + 1), appL_cmul c rs f n]
    exact z4 K c _ _ r

theorem z5 (k y : R) : K.mul (K.mul k K.zero) y = K.zero := by lib_ring

theorem kill_pw (x : R) (rs : List R) (hx : x ∈ rs) (k : R) (n : Nat) :
    appL K rs (fun m => K.mul k (FrobPow4.pw K x m)) n = K.zero := by
  rw [appL_pw, prod_mem K x rs hx]
  exact z5 K k _

theorem one_mul' (y : R) : y = K.mul K.one y := by lib_ring
theorem z6 : K.add K.zero K.zero = (K.zero : R) := by lib_ring

theorem kill_ps (rs : List R) : ∀ as : List R, (∀ a, a ∈ as → a ∈ rs) → ∀ n, appL K rs (psL K as) n = K.zero
  | [], _, n => appL_zero K rs n
  | a :: t, h, n => by
    have e : appL K rs (psL K (a :: t)) n
        = appL K rs (fun m => K.add (K.mul K.one (FrobPow4.pw K a m)) (psL K t m)) n :=
      appL_ext K rs _ _ (fun m => by
        show K.add (FrobPow4.pw K a m) (psL K t m) = K.add (K.mul K.one (FrobPow4.pw K a m)) (psL K t m)
        rw [← one_mul' K]) n
    rw [e, appL_add, kill_pw K a rs (h a (List.Mem.head t)) K.one n,
      kill_ps rs t (fun b hb => h b (List.Mem.tail a hb)) n]
    exact z6 K

theorem nL_split (q : R) (as : List R) (m : Nat) : nL K q as m
    = K.add (K.add (K.mul K.one (FrobPow4.pw K K.one m)) (K.mul K.one (FrobPow4.pw K q m))) (K.mul (K.neg K.one) (psL K as m)) := by
  show K.add (K.add (FrobPow4.pw K K.one m) (FrobPow4.pw K q m)) (K.neg (psL K as m)) = _
  lib_ring

theorem z7 : K.add (K.add K.zero K.zero) (K.mul (K.neg K.one) K.zero) = (K.zero : R) := by lib_ring

/-- **(S − 1)(S − q)(S − α_1) ⋯ (S − α_m) N = 0: the zeta function is rational in every genus.** -/
theorem zeta_recG (q : R) (as : List R) (n : Nat) : appL K (K.one :: q :: as) (nL K q as) n = K.zero := by
  rw [appL_ext K (K.one :: q :: as) _ _ (nL_split K q as) n, appL_add, appL_add,
    appL_cmul K (K.neg K.one) (K.one :: q :: as) (psL K as) n,
    kill_pw K K.one (K.one :: q :: as) (List.Mem.head _) K.one n,
    kill_pw K q (K.one :: q :: as) (List.Mem.tail _ (List.Mem.head _)) K.one n,
    kill_ps K (K.one :: q :: as) as (fun b hb => List.Mem.tail _ (List.Mem.tail _ hb)) n]
  exact z7 K

end

end FrobZetaG

#print axioms FrobZetaG.psL
#print axioms FrobZetaG.nL
#print axioms FrobZetaG.z1
#print axioms FrobZetaG.z2
#print axioms FrobZetaG.prod_mem
#print axioms FrobZetaG.z3
#print axioms FrobZetaG.appL_zero
#print axioms FrobZetaG.z4
#print axioms FrobZetaG.appL_cmul
#print axioms FrobZetaG.z5
#print axioms FrobZetaG.kill_pw
#print axioms FrobZetaG.one_mul'
#print axioms FrobZetaG.z6
#print axioms FrobZetaG.kill_ps
#print axioms FrobZetaG.nL_split
#print axioms FrobZetaG.z7
#print axioms FrobZetaG.zeta_recG

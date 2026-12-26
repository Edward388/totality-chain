/-
  lang/ZarSepN — LGL Shimura step, piece E2 (separatedness for a finite Zariski cover by basic opens). For a list of
  pairs (a_i, f_i) with Σ a_i f_i = 1 (the D(f_i) cover Spec R), a section x vanishing on every D(f_i)
  (f_i^n x = 0 for all i) is zero (zar_sepN), and sections agreeing on every piece are equal (zar_uniqueN). The key
  step: if u^n x = 0 and s^M x = 0 then (u + s)^(n+M) x = 0 (two_ann, double induction), applied along the list to
  u = a f and s = the rest of the sum (ann_list). This extends lang/ZarSep from two opens to any finite cover.
    lc, Ann, ex, pow_step, powR_mul, powR_one, two_ann, ann_list, zar_sepN, zar_uniqueN
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.FrobTrace2
import lib.Semi

namespace ZarSepN

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

/-- Σ a_i f_i over a list of pairs (a_i, f_i). -/
def lc : List (R × R) → R
  | [] => K.zero
  | p :: ps => K.add (K.mul p.1 p.2) (lc ps)

/-- f_i^n x = 0 for every pair of the list. -/
def Ann (n : Nat) (x : R) : List (R × R) → Prop
  | [] => True
  | p :: ps => K.mul (powR K p.2 n) x = K.zero ∧ Ann n x ps

/-- the exponent 1 + n · (length). -/
def ex (n : Nat) : List (R × R) → Nat
  | [] => 1
  | _ :: ps => n + ex n ps

theorem pow_step (q x : R) (N : Nat) : K.mul (powR K q (N + 1)) x = K.mul (powR K q N) (K.mul q x) := by
  show K.mul (K.mul q (powR K q N)) x = K.mul (powR K q N) (K.mul q x)
  lib_ring

theorem powR_mul (a f : R) : ∀ n, powR K (K.mul a f) n = K.mul (powR K a n) (powR K f n)
  | 0 => by
    show K.one = K.mul K.one K.one
    lib_ring
  | n + 1 => by
    show K.mul (K.mul a f) (powR K (K.mul a f) n) = K.mul (K.mul a (powR K a n)) (K.mul f (powR K f n))
    rw [powR_mul a f n]
    lib_ring

theorem powR_one : ∀ N, powR K K.one N = K.one
  | 0 => rfl
  | N + 1 => by
    show K.mul K.one (powR K K.one N) = K.one
    rw [powR_one N]
    lib_ring

/-- **u^n x = 0 and s^M x = 0 give (u + s)^(n+M) x = 0.** -/
theorem two_ann (u s : R) : ∀ n M (x : R), K.mul (powR K u n) x = K.zero → K.mul (powR K s M) x = K.zero →
    K.mul (powR K (K.add u s) (n + M)) x = K.zero
  | 0, M, x, hu, _ => by
    have hx : x = K.zero := (show x = K.mul K.one x by lib_ring).trans hu
    rw [hx]
    lib_ring
  | n + 1, M, x, hu, hs => by
    induction M generalizing x with
    | zero =>
      have hx : x = K.zero := (show x = K.mul K.one x by lib_ring).trans hs
      rw [hx]
      lib_ring
    | succ M ih =>
      have hs' : K.mul (powR K s (M + 1)) x = K.zero := hs
      show K.mul (powR K (K.add u s) (n + 1 + (M + 1))) x = K.zero
      have e : n + 1 + (M + 1) = (n + (M + 1)) + 1 := by lib_nat
      rw [e, pow_step K (K.add u s) x (n + (M + 1))]
      have split : K.mul (powR K (K.add u s) (n + (M + 1))) (K.mul (K.add u s) x)
          = K.add (K.mul (powR K (K.add u s) (n + (M + 1))) (K.mul u x))
              (K.mul (powR K (K.add u s) (n + (M + 1))) (K.mul s x)) := by lib_ring
      rw [split]
      have hu1 : K.mul (powR K u n) (K.mul u x) = K.zero :=
        (show K.mul (powR K u n) (K.mul u x) = K.mul (K.mul u (powR K u n)) x by lib_ring).trans hu
      have hs1 : K.mul (powR K s (M + 1)) (K.mul u x) = K.zero := by
        have e1 : K.mul (powR K s (M + 1)) (K.mul u x) = K.mul u (K.mul (powR K s (M + 1)) x) := by lib_ring
        rw [e1, hs']
        lib_ring
      have h1 := two_ann u s n (M + 1) (K.mul u x) hu1 hs1
      have hu2 : K.mul (powR K u (n + 1)) (K.mul s x) = K.zero := by
        have e2 : K.mul (powR K u (n + 1)) (K.mul s x) = K.mul s (K.mul (powR K u (n + 1)) x) := by lib_ring
        rw [e2, hu]
        lib_ring
      have hs2 : K.mul (powR K s M) (K.mul s x) = K.zero :=
        (show K.mul (powR K s M) (K.mul s x) = K.mul (K.mul s (powR K s M)) x by lib_ring).trans hs'
      have h2 := ih (K.mul s x) hu2 hs2
      have e3 : n + 1 + M = n + (M + 1) := by lib_nat
      rw [e3] at h2
      rw [h1, h2]
      lib_ring

/-- **(Σ a_i f_i)^(ex) x = 0 when every f_i^n x = 0.** -/
theorem ann_list (n : Nat) : ∀ (cs : List (R × R)) (x : R), Ann K n x cs →
    K.mul (powR K (lc K cs) (ex n cs)) x = K.zero
  | [], x, _ => by
    show K.mul (K.mul K.zero K.one) x = K.zero
    lib_ring
  | p :: ps, x, h => by
    have hp := h.1
    have hu : K.mul (powR K (K.mul p.1 p.2) n) x = K.zero := by
      rw [powR_mul K p.1 p.2 n]
      have e : K.mul (K.mul (powR K p.1 n) (powR K p.2 n)) x = K.mul (powR K p.1 n) (K.mul (powR K p.2 n) x) := by
        lib_ring
      rw [e, hp]
      lib_ring
    exact two_ann K (K.mul p.1 p.2) (lc K ps) n (ex n ps) x hu (ann_list n ps x h.2)

/-- **a section vanishing on every D(f_i) of a finite cover is zero.** -/
theorem zar_sepN (cs : List (R × R)) (h1 : lc K cs = K.one) (n : Nat) (x : R) (h : Ann K n x cs) : x = K.zero := by
  have e := ann_list K n cs x h
  rw [h1, powR_one K (ex n cs)] at e
  exact (show x = K.mul K.one x by lib_ring).trans e

/-- **sections agreeing on every D(f_i) of a finite cover are equal.** -/
theorem zar_uniqueN (cs : List (R × R)) (h1 : lc K cs = K.one) (n : Nat) (x y : R)
    (h : Ann K n (K.add x (K.neg y)) cs) : x = y := by
  have hz := zar_sepN K cs h1 n (K.add x (K.neg y)) h
  have e : x = K.add (K.add x (K.neg y)) y := by lib_ring
  rw [e, hz]
  lib_ring

end

end ZarSepN

#print axioms ZarSepN.lc
#print axioms ZarSepN.Ann
#print axioms ZarSepN.ex
#print axioms ZarSepN.pow_step
#print axioms ZarSepN.powR_mul
#print axioms ZarSepN.powR_one
#print axioms ZarSepN.two_ann
#print axioms ZarSepN.ann_list
#print axioms ZarSepN.zar_sepN
#print axioms ZarSepN.zar_uniqueN

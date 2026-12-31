/-
  lib/KumTower.lean — T46 shared library (G1589c): one Kummer step on finite-field data, in a form that can be iterated.

    FFData R        a commutative ring with decidable equality, no zero divisors, 1 ≠ 0, a complete duplicate-free list of
                    its elements, Fermat x^|U| = 1 on the nonzero elements U (= els with 0 erased), characteristic p = p1 + 1
                    and |U| + 1 = p^e
    kum_step        FFData R, r = N + 1 prime, r ∣ |U|  ⇒  ∃ c, FFData on TP R N (the ring R[x]/(x^r − c)) with
                    |U′| + 1 = (|U| + 1)^r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KumNonres
import lib.KumUnits
import lib.KumStepNat

namespace LibKumTower
open DetChain LibRing LibTPoly LibKumRing LibKumFrob LibKumNorm LibKumField LibKumNonres LibKumUnits

structure FFData (R : Type) where
  K : CRing R
  dec : DecidableEq R
  els : List R
  comp : ∀ a, a ∈ els
  dist : LibPoly.Dist els
  nozd : NoZD K
  one_ne : K.one ≠ K.zero
  fer : ∀ x, x ∈ erase dec K.zero els → pw K x (erase dec K.zero els).length = K.one
  p1 : Nat
  hp : LibZp.Prime1 p1
  hch : castN K (p1 + 1) = K.zero
  e : Nat
  hQ : (erase dec K.zero els).length + 1 = (p1 + 1) ^ e

theorem len_eq {T : Type} : ∀ l : List T, len l = l.length
  | [] => rfl
  | _ :: l => by show len l + 1 = l.length + 1; rw [len_eq l]

theorem ne_of_mem_erase {T : Type} (d : DecidableEq T) (z : T) {x : T} : ∀ {l : List T}, x ∈ erase d z l → x ≠ z
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    have h' : x ∈ cond (@decide (a = z) (d a z)) (erase d z l) (a :: erase d z l) := h
    cases e : @decide (a = z) (d a z) with
    | true => rw [e] at h'; exact ne_of_mem_erase d z h'
    | false =>
      rw [e] at h'
      cases h' with
      | head => exact dec_f d e
      | tail _ h'' => exact ne_of_mem_erase d z h''

theorem pow_pow (a : Nat) : ∀ e n : Nat, (a ^ e) ^ n = a ^ (e * n)
  | _, 0 => by show 1 = a ^ 0; rfl
  | e, n + 1 => by
    show (a ^ e) ^ n * a ^ e = a ^ (e * n + e)
    rw [pow_pow a e n, LibKumStepNat.pow_add]

theorem len_units {R : Type} (F : FFData R) : (erase F.dec F.K.zero F.els).length + 1 = F.els.length := by
  rw [← len_eq, ← len_eq]; exact len_erase F.dec F.K.zero (F.comp _) F.dist

/-- **One Kummer step.** -/
theorem kum_step {R : Type} (F : FFData R) (N : Nat) (hN : 1 ≤ N) (hr : LibZp.Prime1 N) (m : Nat)
    (hUm : (erase F.dec F.K.zero F.els).length = (N + 1) * m) :
    ∃ G : FFData (TP R N), G.p1 = F.p1 ∧ (erase G.dec G.K.zero G.els).length + 1 = ((erase F.dec F.K.zero F.els).length + 1) ^ (N + 1) := by
  letI : DecidableEq R := F.dec
  obtain ⟨c, _, hz, _, hf, hc⟩ := kum_field_ex F.K (erase F.dec F.K.zero F.els)
    (fun x hx => mem_erase F.dec F.K.zero hx (F.comp x)) F.fer F.nozd F.one_ne (dist_erase F.dec F.K.zero F.dist)
    N hN hr F.p1 F.hp F.hch F.e m F.hQ hUm
  let K' := kumR F.K N c
  let d' : DecidableEq (TP R N) := decTP N
  let els' := allTP F.els N
  have hlen : (erase d' K'.zero els').length + 1 = ((erase F.dec F.K.zero F.els).length + 1) ^ (N + 1) := by
    rw [← len_eq, len_erase d' K'.zero (mem_allTP F.comp N _) (dist_allTP F.dist N), len_allTP, len_eq, len_units F]
  have hone : K'.one ≠ K'.zero := fun h => F.one_ne (by
    have e1 := congrArg (fun z => coeff F.K N z 0) h
    have a1 : coeff F.K N K'.one 0 = F.K.one := coeff_build F.K N _ 0 (Nat.zero_le N)
    have a0 : coeff F.K N K'.zero 0 = F.K.zero := coeff_build F.K N _ 0 (Nat.zero_le N)
    exact a1.symm.trans (e1.trans a0))
  have hQ' : (erase d' K'.zero els').length + 1 = (F.p1 + 1) ^ (F.e * (N + 1)) := by rw [hlen, F.hQ, pow_pow]
  refine ⟨FFData.mk K' d' els' (mem_allTP F.comp N) (dist_allTP F.dist N) hz hone (fun x hx => ?_) F.p1 F.hp hc (F.e * (N + 1)) hQ', rfl, hlen⟩
  have hx0 := ne_of_mem_erase d' K'.zero hx
  have hfx := hf x
  rw [← hlen] at hfx
  have z : K'.mul x (LibRing.sub K' (pw K' x (erase d' K'.zero els').length) K'.one) = K'.zero := by
    have e2 : K'.mul x (LibRing.sub K' (pw K' x (erase d' K'.zero els').length) K'.one)
        = LibRing.sub K' (K'.mul (pw K' x (erase d' K'.zero els').length) x) x := by lib_ring
    rw [e2]
    have e3 : K'.mul (pw K' x (erase d' K'.zero els').length) x = pw K' x ((erase d' K'.zero els').length + 1) := rfl
    rw [e3, hfx]; lib_ring
  cases hz _ _ z with
  | inl h => exact absurd h hx0
  | inr h =>
    rw [show pw K' x (erase d' K'.zero els').length
      = K'.add (LibRing.sub K' (pw K' x (erase d' K'.zero els').length) K'.one) K'.one by lib_ring, h]; lib_ring

end LibKumTower

#print axioms LibKumTower.pow_pow
#print axioms LibKumTower.len_units
#print axioms LibKumTower.kum_step

#print axioms LibKumTower.len_eq
#print axioms LibKumTower.ne_of_mem_erase

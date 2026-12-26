/-
  T330 piece 2932. found/Pnp2932 -- cell 3, step C2e-7c: the decider Fp in the table step.
  hf_fp: on a base assignment e that holds the level list (50), the counter (51), the flag (53), notL T (55) and the
  zero word (57), with the working registers empty, the decider Fp of Pnp2930 satisfies HF (Pnp2931) for
  F v = xb [T <= fzL 0 Ls v] fl on words of w + 1 bits, at width W = w + 1 + k1. dec_sat plugs it into dec_allC:
  the whole register program fP Fp decides anyF F over the zeta table. thr_maj turns the test [t <= z] into the
  majority test of maj_z (Pnp2923) when 2 t is K + 1 or K + 2.
    * pow_le_add, len_Fp, hf_fp, dec_sat, thr_maj.
  CIC dependence: none.
-/
import found.Pnp2930
import found.Pnp2931
import lib.Semi
namespace Found.Pnp2932
set_option autoImplicit false
open Found.Pnp20 (Ins revApp)
open Found.Pnp2879 (RunsI)
open Found.Pnp2869 (rep)
open Found.Pnp2873 (val)
open Found.Pnp2893 (pw2)
open Found.Pnp2897 (mks)
open Found.Pnp2899 (tblM)
open Found.Pnp2912 (zB)
open Found.Pnp2913 (isNe)
open Found.Pnp2915 (fP)
open Found.Pnp2917 (notL val_lt)
open Found.Pnp2928 (Lev GoodAll encL fzL)
open Found.Pnp2930 (Fp fp_run)
open Found.Pnp2931 (Agr HF dec_allC)
open Found.Pnp2927 (ble_false)
open LibAccZetaTree (zeta insL)

theorem pow_le_add (a : Nat) : forall (d : Nat), 2 ^ a <= 2 ^ (a + d)
  | 0 => Nat.le_refl _
  | d + 1 => by
    show 2 ^ a <= 2 ^ (a + d + 1)
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.le_trans (pow_le_add a d) (Nat.le_add_right _ _)

set_option maxRecDepth 100000 in
theorem len_Fp : Fp.length = 341 := rfl

/-- the step bound of Fp on words of w + 1 bits. -/
def cFp (w k1 : Nat) (Ls : List Lev) : Nat :=
  6 * (w + 1) + 7 * (k1 + 1) + 7 * (encL (w + 1 + k1) Ls []).length + 7 * Ls.length + 8 +
    (Ls.length * ((w + 1 + k1 + 1) * (25 * (w + 1 + k1) + 98) + 26) + 1) + (18 * (w + 1 + k1 + 1) + 11)

/-- **The decider Fp satisfies HF.** -/
theorem hf_fp (w k1 : Nat) (Ls : List Lev) (K T : List Bool) (fl : Bool) (hg : GoodAll (w + 1 + k1) 0 Ls)
    (hK : K.length = Ls.length) (hT : T.length = w + 1 + k1 + 1) (hTlt : val T < 2 ^ (w + 1 + k1))
    (e : Nat -> List Bool) (e50 : e 50 = revApp (encL (w + 1 + k1) Ls []) []) (e51 : e 51 = revApp K [])
    (e53 : e 53 = [fl]) (e55 : e 55 = revApp (notL T) []) (e57 : e 57 = rep (k1 + 1) false)
    (e21 : e 21 = []) (e22 : e 22 = []) (e23 : e 23 = []) (e24 : e 24 = []) (e25 : e 25 = []) (e26 : e 26 = []) (e27 : e 27 = []) (e29 : e 29 = []) (e30 : e 30 = []) (e31 : e 31 = []) (e32 : e 32 = []) (e33 : e 33 = []) (e34 : e 34 = []) (e35 : e 35 = []) (e36 : e 36 = []) (e37 : e 37 = []) (e38 : e 38 = []) (e39 : e 39 = []) (e40 : e 40 = []) (e41 : e 41 = []) (e42 : e 42 = []) (e43 : e 43 = []) (e44 : e 44 = []) (e45 : e 45 = []) (e46 : e 46 = []) (e52 : e 52 = []) (e56 : e 56 = []) (e58 : e 58 = []) (e59 : e 59 = []) (e60 : e 60 = []) :
    HF Fp (fun v => LibAccLayerC.xb (Nat.ble (val T) (fzL 0 Ls v)) fl) w (cFp w k1 Ls) e := by
  intro s x hs hA h14 h16
  have hw : s.length + (k1 + 1) = w + 1 + k1 + 1 := by rw [hs]; lib_nat
  have hsv : val s < 2 ^ (w + 1 + k1) := by
    have h := val_lt s
    rw [hs] at h
    exact Nat.lt_of_lt_of_le h (pow_le_add (w + 1) k1)
  have g : forall k, Nat.ble 17 k = true -> x k = e k := fun k hk => hA k (Nat.le_of_ble_eq_true hk)
  have ⟨n, y, hn, q, a14, a16, ao⟩ := fp_run (w + 1 + k1) (k1 + 1) Ls K T fl hg hK hT hTlt s hw hsv x h14 h16
    ((g 50 rfl).trans e50) ((g 51 rfl).trans e51) ((g 53 rfl).trans e53) ((g 55 rfl).trans e55)
    ((g 57 rfl).trans e57) ((g 21 rfl).trans e21) ((g 22 rfl).trans e22) ((g 23 rfl).trans e23) ((g 24 rfl).trans e24) ((g 25 rfl).trans e25) ((g 26 rfl).trans e26) ((g 27 rfl).trans e27) ((g 29 rfl).trans e29) ((g 30 rfl).trans e30) ((g 31 rfl).trans e31) ((g 32 rfl).trans e32) ((g 33 rfl).trans e33) ((g 34 rfl).trans e34) ((g 35 rfl).trans e35) ((g 36 rfl).trans e36) ((g 37 rfl).trans e37) ((g 38 rfl).trans e38) ((g 39 rfl).trans e39) ((g 40 rfl).trans e40) ((g 41 rfl).trans e41) ((g 42 rfl).trans e42) ((g 43 rfl).trans e43) ((g 44 rfl).trans e44) ((g 45 rfl).trans e45) ((g 46 rfl).trans e46) ((g 52 rfl).trans e52) ((g 56 rfl).trans e56) ((g 58 rfl).trans e58) ((g 59 rfl).trans e59) ((g 60 rfl).trans e60)
  rw [hs] at hn
  have q' : RunsI Fp n 0 x Fp.length y := by rw [len_Fp]; exact q
  exact ⟨n, y, hn, q', a14, a16, ao⟩

/-- **The table step with the decider Fp: one register program decides anyF over the zeta table.** -/
theorem dec_sat (w k k1 : Nat) (L : List (List Nat)) (Ls : List Lev) (K T : List Bool) (fl : Bool)
    (hg : GoodAll (w + 1 + k1) 0 Ls) (hK : K.length = Ls.length) (hT : T.length = w + 1 + k1 + 1)
    (hTlt : val T < 2 ^ (w + 1 + k1)) (c c2 : List Bool) (x : Nat -> List Bool)
    (x50 : x 50 = revApp (encL (w + 1 + k1) Ls []) []) (x51 : x 51 = revApp K []) (x53 : x 53 = [fl])
    (x55 : x 55 = revApp (notL T) []) (x57 : x 57 = rep (k1 + 1) false)
    (x21 : x 21 = []) (x22 : x 22 = []) (x23 : x 23 = []) (x24 : x 24 = []) (x25 : x 25 = []) (x26 : x 26 = []) (x27 : x 27 = []) (x29 : x 29 = []) (x30 : x 30 = []) (x31 : x 31 = []) (x32 : x 32 = []) (x33 : x 33 = []) (x34 : x 34 = []) (x35 : x 35 = []) (x36 : x 36 = []) (x37 : x 37 = []) (x38 : x 38 = []) (x39 : x 39 = []) (x40 : x 40 = []) (x41 : x 41 = []) (x42 : x 42 = []) (x43 : x 43 = []) (x44 : x 44 = []) (x45 : x 45 = []) (x46 : x 46 = []) (x52 : x 52 = []) (x56 : x 56 = []) (x58 : x 58 = []) (x59 : x 59 = []) (x60 : x 60 = [])
    (hc : c.length = k) (hc2 : c2.length = k) (hB : L.length * pw2 k < 2 ^ (w + 1))
    (h9 : x 9 = tblM [mks 0 k L] []) (h11 : x 11 = c) (h12 : x 12 = c2) (h13 : x 13 = rep (w + 1) true)
    (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) (h14 : x 14 = []) (h15 : x 15 = [])
    (h16 : x 16 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool =>
      n <= zB w k L.length + (pw2 k * (4 * (w + 1) + cFp w k1 Ls + 8) + 2) /\
      RunsI (fP Fp) n 0 x (374 + (12 + (Fp.length + 3))) y /\
      isNe (y 15) = LibAccSatTable.anyF (fun v => LibAccLayerC.xb (Nat.ble (val T) (fzL 0 Ls v)) fl)
        (zeta (insL L k)) :=
  dec_allC w k (cFp w k1 Ls) L _ Fp x
    (hf_fp w k1 Ls K T fl hg hK hT hTlt x x50 x51 x53 x55 x57 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x52 x56 x58 x59 x60)
    c c2 x (fun _ _ => rfl) hc hc2 hB h9 h11 h12 h13 h0 h1 h2 h3 h4 h5 h6 h7 h8 h10 h14 h15 h16

/-- **The threshold test is the majority test.** -/
theorem thr_maj (t z K : Nat) (h1 : K < 2 * t) (h2 : 2 * t <= K + 2) : Nat.ble t z = !(Nat.ble (2 * z) K) := by
  cases hb : Nat.ble t z with
  | true =>
    have hle := Nat.le_of_ble_eq_true hb
    have : K < 2 * z := Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left 2 hle)
    rw [ble_false this]; rfl
  | false =>
    have hn : Not (t <= z) := fun h => by
      have := (Nat.ble_eq_true_of_le h).symm.trans hb
      cases this
    have hlt : z < t := Nat.gt_of_not_le hn
    have h3 : 2 * (z + 1) <= 2 * t := Nat.mul_le_mul_left 2 hlt
    have e2 : 2 * (z + 1) = 2 * z + 2 := Nat.mul_succ 2 z
    rw [e2] at h3
    have h4 : 2 * z + 2 <= K + 2 := Nat.le_trans h3 h2
    have h5 : 2 * z <= K := Found.Pnp2923.le_cancel_r h4
    rw [Nat.ble_eq_true_of_le h5]; rfl

end Found.Pnp2932

#print axioms Found.Pnp2932.pow_le_add
#print axioms Found.Pnp2932.len_Fp
#print axioms Found.Pnp2932.hf_fp
#print axioms Found.Pnp2932.dec_sat
#print axioms Found.Pnp2932.thr_maj

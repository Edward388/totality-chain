/-
  T330 piece 2419. found/Pnp2419 -- the cost of the end-case scan is polynomial on the end case (cell 3, step (S0')).

  With n0 = 2|c|+1, B = n0^(k+1) and R = Rof k c = n0 + B + 2, the end case of the lazy diagonal is 2^R <= |z|
  (Pnp2408.pow_half). sc_poly: then the scan of Pnp2417 run on enc z [] takes at most CS k * |z|^(k+3) steps.
  The 2^(B+1) rounds cost at most 708 Tt each (kb_le), and 2^(B+1) (n0+1)^(k+3) <= 2^((k+3) R) <= |z|^(k+3)
  (key_le) because n+1 <= 2^n (lt_pow2); the other parts of the scan are linear in |z| or polynomial in n0.
    * lt_pow2, pow_add2, pow_pow2, kb_gen, kb_le, pb, T0le, B_le, n_le, key_le, sh_le, rr, sum_le, CS, sc_poly.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2418
import lib.Semi

namespace Found.Pnp2419

set_option autoImplicit false

open Found.Pnp23 (tr tr_len)
open Found.Pnp4 (enc dbl)
open Found.Pnp2391 (powB)
open Found.Pnp2403 (pow_mono_base pow_k3 pow_ge one_mul')
open Found.Pnp2409 (Rof)
open Found.Pnp2411 (pow2_mono)
open Found.Pnp2412 (Z0 shB len_dbl)
open Found.Pnp2415 (ltB)
open Found.Pnp2417 (Ef Ef_pow F Tt Bv Kb scB len_Z0 len_enc)

theorem lt_pow2 : forall n : Nat, n + 1 <= 2 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    have ih := lt_pow2 n
    show n + 1 + 1 <= 2 ^ n * 2
    have p : 1 <= 2 ^ n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) ih
    have e : 2 ^ n * 2 = 2 ^ n + 2 ^ n := by lib_nat
    rw [e]
    exact Nat.add_le_add ih p

theorem pow_add2 (a : Nat) : forall b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show 2 ^ (a + b) * 2 = 2 ^ a * (2 ^ b * 2)
    rw [pow_add2 a b]
    exact Found.Owf10.mul_assoc' _ _ _

theorem pow_pow2 (a : Nat) : forall j : Nat, (2 ^ a) ^ j = 2 ^ (a * j)
  | 0 => rfl
  | j + 1 => by
    show (2 ^ a) ^ j * 2 ^ a = 2 ^ (a * j + a)
    rw [pow_pow2 a j, pow_add2]

theorem kb_gen (B n U P : Nat) (hP : P = 2 * n + 2) :
    F B P (2 * n + (B + 1 + 1)) B U + ltB B (B + 1) = 144 * B + 180 * n + 81 * U + 303 := by
  rw [hP]
  show 0 + (10 * B + 3) + (10 * B + 3) + (2 * B + B + 2) + (10 * B + 3) + (3 * B + 1) + (10 * (2 * n + 2) + 3) + 1 +
    U + 1 + 1 + (80 * (2 * n + (B + 1 + 1) + U + 1) + (6 * B + 6) + 1) +
    (0 + (10 * B + 3) + (10 * (B + 1) + 3) + (2 * B + 2)) = 144 * B + 180 * n + 81 * U + 303
  lib_nat

theorem kb_le (B n T : Nat) (hB : B <= T) (hn : n <= T) (h1 : 1 <= T) :
    144 * B + 180 * n + 81 * T + 303 <= 708 * T := by
  have a := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 144 hB) (Nat.mul_le_mul_left 180 hn))
    (Nat.le_refl (81 * T))) (Nat.mul_le_mul_left 303 h1)
  have e : 144 * T + 180 * T + 81 * T + 303 * T = 708 * T := by lib_nat
  rw [e] at a
  exact a

theorem pb (n A : Nat) (hA : 1 <= A) : 1 * A * (7 * n + 12) + 4 <= 16 * ((n + 1) * (n + 1) * A) := by
  have h1 : 7 * n + 12 <= 12 * (n + 1) := by
    have e : 12 * (n + 1) = 7 * n + 12 + 5 * n := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  have h2 : 1 * A * (7 * n + 12) <= 12 * ((n + 1) * (n + 1) * A) := by
    have a := Nat.mul_le_mul_left (1 * A) h1
    have b : 1 * A * (12 * (n + 1)) <= 1 * A * (12 * (n + 1)) * (n + 1) :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le n)))
    have e : 1 * A * (12 * (n + 1)) * (n + 1) = 12 * ((n + 1) * (n + 1) * A) := by lib_nat
    rw [e] at b
    exact Nat.le_trans a b
  have h3 : 4 <= 4 * ((n + 1) * (n + 1) * A) := by
    have q : 1 <= (n + 1) * (n + 1) * A :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (Nat.succ_le_succ (Nat.zero_le n))) hA
    exact Nat.mul_le_mul_left 4 q
  have a := Nat.add_le_add h2 h3
  have e : 12 * ((n + 1) * (n + 1) * A) + 4 * ((n + 1) * (n + 1) * A) = 16 * ((n + 1) * (n + 1) * A) := by lib_nat
  rw [e] at a
  exact a

theorem T0le (n k : Nat) : (n + 1) ^ (k + 1) <= (n + 1) ^ (k + 3) := by
  rw [pow_k3]
  have q : 1 <= (n + 1) * (n + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (Nat.succ_le_succ (Nat.zero_le n))
  have a := Nat.mul_le_mul_right ((n + 1) ^ (k + 1)) q
  rw [Nat.one_mul] at a
  exact a

theorem B_le (n k : Nat) : 1 * n ^ (k + 1) <= (n + 1) ^ (k + 3) := by
  rw [one_mul']
  exact Nat.le_trans (pow_mono_base n (n + 1) (Nat.le_succ n) (k + 1)) (T0le n k)

theorem n_le (n k : Nat) : n + 1 <= (n + 1) ^ (k + 3) := pow_ge n (k + 2)

theorem key_le (k n B m : Nat) (hX : 2 ^ (n + B + 2) <= m) : 2 ^ (B + 1) * (n + 1) ^ (k + 3) <= m ^ (k + 3) := by
  have t0 : (n + 1) ^ (k + 3) <= 2 ^ (n * (k + 3)) := by
    rw [← pow_pow2]
    exact pow_mono_base _ _ (lt_pow2 n) (k + 3)
  have a := Nat.mul_le_mul_left (2 ^ (B + 1)) t0
  rw [← pow_add2] at a
  have d : B + 1 + n * (k + 3) <= (n + B + 2) * (k + 3) := by
    have e : (n + B + 2) * (k + 3) = B + 1 + n * (k + 3) + (B * (k + 2) + 2 * k + 5) := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  have b := Nat.le_trans a (pow2_mono _ _ d)
  rw [← pow_pow2] at b
  exact Nat.le_trans b (pow_mono_base _ _ hX (k + 3))

theorem sh_le (m c : Nat) (hc : c <= m) (h1 : 1 <= m) :
    12 * (2 * m + (0 + 1 + 1)) + 13 * m + 11 + (m + 1) + (10 * m + 4) + (10 * c + 3) + 1 + (10 * c + 3) +
      (3 * c + 1) + (4 * (2 * c + 1) + 1) + 1 + 1 + (3 * (2 * (2 * c + 1)) + 1) + (4 * c + 2) <= 159 * m := by
  have e : 12 * (2 * m + (0 + 1 + 1)) + 13 * m + 11 + (m + 1) + (10 * m + 4) + (10 * c + 3) + 1 + (10 * c + 3) +
      (3 * c + 1) + (4 * (2 * c + 1) + 1) + 1 + 1 + (3 * (2 * (2 * c + 1)) + 1) + (4 * c + 2) =
      48 * m + 47 * c + 64 := by lib_nat
  rw [e]
  have a := Nat.add_le_add (Nat.add_le_add (Nat.le_refl (48 * m)) (Nat.mul_le_mul_left 47 hc))
    (Nat.mul_le_mul_left 64 h1)
  have e2 : 48 * m + 47 * m + 64 * m = 159 * m := by lib_nat
  rw [e2] at a
  exact a

theorem rr (E a C T : Nat) : E * (a * (C * T)) = (a * C) * (E * T) := by lib_nat

def CS (k : Nat) : Nat := 167 + 16 * (k + 1) + 708 * (16 * k + 3790)

theorem sum_le (P1 A S P B EK Mk : Nat) (hS : S <= 159 * Mk) (hP : P <= P1 * Mk) (hB : 3 * B + 1 <= 4 * Mk)
    (hEK : EK <= A * Mk) (h1 : 1 <= Mk) :
    S + 1 + P + 1 + (3 * B + 1) + EK + 1 + 1 <= (167 + P1 + A) * Mk := by
  have a := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add hS h1) hP) h1) hB) hEK) h1) h1
  have e : 159 * Mk + Mk + P1 * Mk + Mk + 4 * Mk + A * Mk + Mk + Mk = (167 + P1 + A) * Mk := by
    lib_nat
  rw [e] at a
  exact a

theorem sc_poly (k : Nat) (z c : List Bool) (hX : 2 ^ (Rof k c) <= z.length) :
    scB k z [] c <= CS k * z.length ^ (k + 3) := by
  have hR : Rof k c = (2 * c.length + 1) + 1 * (2 * c.length + 1) ^ (k + 1) + 2 := rfl
  have hX' : 2 ^ ((2 * c.length + 1) + 1 * (2 * c.length + 1) ^ (k + 1) + 2) <= z.length := by
    rw [← hR]
    exact hX
  have hm : 2 * c.length + 1 + 1 * (2 * c.length + 1) ^ (k + 1) + 2 + 1 <= z.length := Nat.le_trans (lt_pow2 _) hX'
  have hn : 2 * c.length + 1 <= z.length :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_succ _))) hm
  have hcm : c.length <= z.length :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_left c.length c.length) (Nat.le_of_eq (by lib_nat))) (Nat.le_trans (Nat.le_succ _) hn)
  have h1m : 1 <= z.length := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hn
  obtain ⟨m', hm'⟩ := Found.Pnp2413.le_split 1 z.length h1m
  have hMk : z.length <= z.length ^ (k + 3) := by
    rw [hm']
    exact pow_ge m' (k + 2)
  have h1 : 1 <= z.length ^ (k + 3) := Nat.le_trans h1m hMk
  have key := key_le k (2 * c.length + 1) (1 * (2 * c.length + 1) ^ (k + 1)) z.length hX'
  have T1 : 1 <= (2 * c.length + 1 + 1) ^ (k + 3) := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (n_le _ k)
  have hTt : (2 * c.length + 1 + 1) ^ (k + 3) <= Tt k (2 * c.length + 1) := by
    have a := Nat.mul_le_mul_right ((2 * c.length + 1 + 1) ^ (k + 3))
      (Nat.succ_le_succ (Nat.zero_le (16 * k + 3789)))
    rw [Nat.one_mul] at a
    exact a
  have hT0M : (2 * c.length + 1 + 1) ^ (k + 3) <= z.length ^ (k + 3) := by
    have p : 1 <= 2 ^ (1 * (2 * c.length + 1) ^ (k + 1) + 1) :=
      Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (lt_pow2 _)
    have a := Nat.mul_le_mul_right ((2 * c.length + 1 + 1) ^ (k + 3)) p
    rw [Nat.one_mul] at a
    exact Nat.le_trans a key
  have hKb : Kb k (Z0 c) <= 708 * Tt k (2 * c.length + 1) := by
    have e1 : Kb k (Z0 c) = F (1 * (2 * c.length + 1) ^ (k + 1)) (dbl (Z0 c) ++ tr 2).length
        (2 * (2 * c.length + 1) + (1 * (2 * c.length + 1) ^ (k + 1) + 1 + 1)) (1 * (2 * c.length + 1) ^ (k + 1))
        (Tt k (2 * c.length + 1)) + ltB (1 * (2 * c.length + 1) ^ (k + 1)) (1 * (2 * c.length + 1) ^ (k + 1) + 1) := by
      show F (1 * (Z0 c).length ^ (k + 1)) (dbl (Z0 c) ++ tr 2).length
        (2 * (Z0 c).length + (1 * (Z0 c).length ^ (k + 1) + 1 + 1)) (1 * (Z0 c).length ^ (k + 1))
        (Tt k (Z0 c).length) + ltB (1 * (Z0 c).length ^ (k + 1)) (1 * (Z0 c).length ^ (k + 1) + 1) = _
      rw [len_Z0]
    have hP : (dbl (Z0 c) ++ tr 2).length = 2 * (2 * c.length + 1) + 2 := by
      rw [Found.Pnp2398.len_appG, len_dbl, len_Z0, tr_len]
    rw [e1, kb_gen _ _ _ _ hP]
    have hB := Nat.le_trans (B_le (2 * c.length + 1) k) hTt
    have hn := Nat.le_trans (Nat.le_trans (Nat.le_succ _) (n_le (2 * c.length + 1) k)) hTt
    exact kb_le _ _ _ hB hn (Nat.le_trans T1 hTt)
  have hEK : (Ef (Bv k (Z0 c)) + 1) * Kb k (Z0 c) <= 708 * (16 * k + 3790) * z.length ^ (k + 3) := by
    have eB : Bv k (Z0 c) = 1 * (2 * c.length + 1) ^ (k + 1) := by
      show 1 * (Z0 c).length ^ (k + 1) = _
      rw [len_Z0]
    rw [eB, Ef_pow]
    have a := Nat.mul_le_mul_left (2 ^ (1 * (2 * c.length + 1) ^ (k + 1) + 1)) hKb
    have e : 2 ^ (1 * (2 * c.length + 1) ^ (k + 1) + 1) * (708 * Tt k (2 * c.length + 1)) =
        (708 * (16 * k + 3790)) * (2 ^ (1 * (2 * c.length + 1) ^ (k + 1) + 1) * (2 * c.length + 1 + 1) ^ (k + 3)) := by
      show 2 ^ (1 * (2 * c.length + 1) ^ (k + 1) + 1) * (708 * ((16 * k + 3790) * (2 * c.length + 1 + 1) ^ (k + 3))) = _
      exact rr _ _ _ _
    rw [e] at a
    exact Nat.le_trans a (Nat.mul_le_mul_left _ key)
  have hS : shB z [] c <= 159 * z.length ^ (k + 3) := by
    have a : shB z [] c <= 159 * z.length := by
      show 12 * (enc z []).length + 13 * z.length + 11 + (z.length + 1) + (10 * z.length + 4) + (10 * c.length + 3) + 1 +
        (10 * c.length + 3) + (3 * c.length + 1) + (4 * (Z0 c).length + 1) + 1 + 1 + (3 * (2 * (Z0 c).length) + 1) +
        (4 * c.length + 2) <= _
      rw [len_enc, len_Z0]
      exact sh_le z.length c.length hcm h1m
    exact Nat.le_trans a (Nat.mul_le_mul_left 159 hMk)
  have hP : powB (k + 1) 1 (2 * c.length + 1) <= 16 * (k + 1) * z.length ^ (k + 3) := by
    have a := Found.Pnp2399.powB_le (2 * c.length + 1) (k + 1) 1
    have A1 : 1 <= (2 * c.length + 1 + 1) ^ (k + 1) := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (pow_ge _ k)
    have b := pb (2 * c.length + 1) _ A1
    rw [← pow_k3] at b
    have c1 := Nat.le_trans a (Nat.mul_le_mul_left (k + 1) b)
    have e : (k + 1) * (16 * (2 * c.length + 1 + 1) ^ (k + 3)) = 16 * (k + 1) * (2 * c.length + 1 + 1) ^ (k + 3) := by
      lib_nat
    rw [e] at c1
    exact Nat.le_trans c1 (Nat.mul_le_mul_left _ hT0M)
  have hB : 3 * Bv k (Z0 c) + 1 <= 4 * z.length ^ (k + 3) := by
    show 3 * (1 * (Z0 c).length ^ (k + 1)) + 1 <= _
    rw [len_Z0]
    have a := Nat.add_le_add (Nat.mul_le_mul_left 3 (B_le (2 * c.length + 1) k)) T1
    have e : 3 * (2 * c.length + 1 + 1) ^ (k + 3) + (2 * c.length + 1 + 1) ^ (k + 3) =
        4 * (2 * c.length + 1 + 1) ^ (k + 3) := by lib_nat
    rw [e] at a
    exact Nat.le_trans a (Nat.mul_le_mul_left 4 hT0M)
  exact sum_le (16 * (k + 1)) (708 * (16 * k + 3790)) _ _ _ _ _ hS hP hB hEK h1

end Found.Pnp2419

#print axioms Found.Pnp2419.lt_pow2
#print axioms Found.Pnp2419.pow_add2
#print axioms Found.Pnp2419.pow_pow2
#print axioms Found.Pnp2419.kb_gen
#print axioms Found.Pnp2419.kb_le
#print axioms Found.Pnp2419.pb
#print axioms Found.Pnp2419.T0le
#print axioms Found.Pnp2419.B_le
#print axioms Found.Pnp2419.n_le
#print axioms Found.Pnp2419.key_le
#print axioms Found.Pnp2419.sh_le
#print axioms Found.Pnp2419.rr
#print axioms Found.Pnp2419.sum_le
#print axioms Found.Pnp2419.sc_poly

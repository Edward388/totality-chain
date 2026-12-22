import lib.acc.AccLayGen
/-
  lib/acc/AccLayBound.lean — T46 shared library, P vs NP cell 5' (round 336, wall W57). An explicit tower form of the
  any-depth bound of AccLayGen: one layer step satisfies stepB m B ≤ 2^(3 m B + 7) (stepB_le), so with all layer sizes
  and the bottom fan ≤ s the size bound bnd is at most itF s d 2, the d-fold iterate of B ↦ 2^(3 s B + 7) (bnd_le), and
  lay_tower: a layered MOD_6 circuit of depth d + 1 over s < 2 · 3^k general bottom gates with all layers of size ≤ s
  computing MOD_5 on n ≥ (2 s0 + 3^k) · 4 (2b + 8) bits has 2^(b+1) ≤ 2 + itF s (d + 1) 2.
    pw2_add, pw2_pos', lt_pw2, pwB_le, stepB_le, pw2_mono, Fs, itF, allLe, bnd_le, lay_tower
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccLayBound
open LibAccMixedExp (pw2 pw2_le)
open LibAccLayer (LG pwB stepB bnd)
open LibAccLayGen (BG ComputesLG lay_exp)
open LibAccLucasT (pw3)

theorem pw2_add (a : Nat) : ∀ b, pw2 (a + b) = pw2 a * pw2 b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show 2 * pw2 (a + b) = pw2 a * (2 * pw2 b)
    rw [pw2_add a b]
    generalize pw2 a = A
    generalize pw2 b = C
    lib_nat

theorem pw2_pos' : ∀ k, 1 ≤ pw2 k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.le_trans (pw2_pos' k) (show pw2 k ≤ 2 * pw2 k from Nat.le_mul_of_pos_left _ (by decide))

theorem lt_pw2 : ∀ x, x + 1 ≤ pw2 x
  | 0 => Nat.le_refl 1
  | x + 1 => by
    show x + 1 + 1 ≤ 2 * pw2 x
    rw [Nat.two_mul]
    exact Nat.add_le_add (lt_pw2 x) (pw2_pos' x)

theorem pwB_le (B : Nat) : ∀ m, pwB (1 + B) m ≤ pw2 (m * B)
  | 0 => by show 1 ≤ pw2 (0 * B); rw [Nat.zero_mul]; exact Nat.le_refl 1
  | m + 1 => by
    show pwB (1 + B) m * (1 + B) ≤ pw2 ((m + 1) * B)
    rw [Nat.succ_mul, pw2_add]
    exact Nat.mul_le_mul (pwB_le B m) (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 B)) (lt_pw2 B))

theorem pw2_mono (a b : Nat) (h : a ≤ b) : pw2 a ≤ pw2 b :=
  match Nat.le.dest h with
  | ⟨d, e⟩ => by rw [← e]; exact pw2_le a d

/-- **One layer step: stepB m B ≤ 2^(3 m B + 7).** -/
theorem stepB_le (m B : Nat) : stepB m B ≤ pw2 (3 * (m * B) + 7) := by
  have hP := pwB_le B m
  show 1 + 2 * ((1 + pwB (1 + B) m) * (1 + (2 + m * B) + (2 + m * B) * (2 + m * B))) ≤ _
  generalize pwB (1 + B) m = P at hP
  generalize m * B = X at hP ⊢
  have hX1 : 1 + P ≤ pw2 (X + 1) := by
    show 1 + P ≤ 2 * pw2 X
    rw [Nat.two_mul, Nat.add_comm 1 P]
    exact Nat.add_le_add hP (pw2_pos' X)
  have hX2 : 2 + X ≤ pw2 (X + 1) := by
    rw [Nat.add_comm 2 X]; exact lt_pw2 (X + 1)
  have hQ := pw2_pos' (X + 1)
  have e6 : pw2 (3 * X + 7) = 2 * (2 * (2 * (2 * (pw2 (X + 1) * (pw2 (X + 1) * pw2 (X + 1)))))) := by
    rw [show 3 * X + 7 = (X + 1) + (X + 1) + (X + 1) + 4 by lib_nat, pw2_add, pw2_add, pw2_add]
    show _ = 2 * (2 * (2 * (2 * (pw2 (X + 1) * (pw2 (X + 1) * pw2 (X + 1))))))
    generalize pw2 (X + 1) = Q
    show Q * Q * Q * (2 * (2 * (2 * (2 * 1)))) = _
    lib_nat
  rw [e6]
  generalize pw2 (X + 1) = Q at hX1 hX2 hQ
  generalize 2 + X = Z at hX2
  have a1 : 1 ≤ Q * Q := Nat.mul_le_mul hQ hQ
  have a2 : Z ≤ Q * Q := Nat.le_trans hX2 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one Q).symm) (Nat.mul_le_mul_left Q hQ))
  have a3 : Z * Z ≤ Q * Q := Nat.mul_le_mul hX2 hX2
  have s1 : 1 + Z + Z * Z ≤ 4 * (Q * Q) := by
    rw [show 4 * (Q * Q) = Q * Q + Q * Q + Q * Q + Q * Q by lib_nat]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add a1 a2) a3) (Nat.le_add_right _ _)
  have s2 : (1 + P) * (1 + Z + Z * Z) ≤ Q * (4 * (Q * Q)) := Nat.mul_le_mul hX1 s1
  have hR : 1 ≤ Q * (Q * Q) := Nat.mul_le_mul hQ a1
  have s4 : 2 * ((1 + P) * (1 + Z + Z * Z)) ≤ 8 * (Q * (Q * Q)) := by
    rw [show 8 * (Q * (Q * Q)) = 2 * (Q * (4 * (Q * Q))) by lib_nat]
    exact Nat.mul_le_mul_left 2 s2
  have s5 : 1 ≤ 8 * (Q * (Q * Q)) := Nat.le_trans hR (Nat.le_mul_of_pos_left _ (by decide))
  exact Nat.le_trans (Nat.add_le_add s5 s4) (Nat.le_of_eq (by lib_nat))

def Fs (s B : Nat) : Nat := pw2 (3 * (s * B) + 7)

def itF (s : Nat) : Nat → Nat → Nat
  | 0, B => B
  | d + 1, B => itF s d (Fs s B)

def allLe (s : Nat) : List (Prod Nat (Nat → LG)) → Prop
  | [] => True
  | p :: Ls => p.1 ≤ s ∧ allLe s Ls

/-- **With all layer sizes ≤ s, bnd is at most the iterate itF.** -/
theorem bnd_le (s : Nat) : ∀ (Ls : List (Prod Nat (Nat → LG))) (m B B' : Nat), allLe s Ls → m ≤ s → B ≤ B' →
    bnd m B Ls ≤ itF s Ls.length B'
  | [], _, _, _, _, _, hB => hB
  | (m', _) :: Ls, m, B, B', ⟨h1, h2⟩, hm, hB =>
    bnd_le s Ls m' (stepB m B) (Fs s B') h2 h1
      (Nat.le_trans (stepB_le m B) (pw2_mono _ _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.mul_le_mul hm hB)) 7)))

/-- **Tower form of the any-depth bound (cell 5', wall W57): bottom fan and all d + 1 layer sizes ≤ s,
  s0 < 2 · 3^k, n ≥ (2 s0 + 3^k) · 4 (2b + 8) ⇒ 2^(b+1) ≤ 2 + itF s (d + 1) 2.** -/
theorem lay_tower (Gs : List BG) (m1 : Nat) (G1 : Nat → LG) (Ls : List (Prod Nat (Nat → LG))) (s k n b : Nat)
    (h0 : Gs.length ≤ s) (h1 : m1 ≤ s) (hL : allLe s Ls) (hs : Gs.length < 2 * pw3 k)
    (hn : (2 * Gs.length + pw3 k) * (4 * (b + 2 + 2 + b + 4)) ≤ n)
    (hf : ComputesLG n Gs m1 G1 Ls) : pw2 (b + 1) ≤ 2 + itF s (Ls.length + 1) 2 :=
  Nat.le_trans (lay_exp Gs m1 G1 Ls k n b hs hn hf)
    (Nat.add_le_add_left (bnd_le s ((m1, G1) :: Ls) Gs.length 2 2 ⟨h1, hL⟩ h0 (Nat.le_refl 2)) 2)

end LibAccLayBound

#print axioms LibAccLayBound.pw2_add
#print axioms LibAccLayBound.pw2_pos'
#print axioms LibAccLayBound.lt_pw2
#print axioms LibAccLayBound.pwB_le
#print axioms LibAccLayBound.pw2_mono
#print axioms LibAccLayBound.stepB_le
#print axioms LibAccLayBound.bnd_le
#print axioms LibAccLayBound.lay_tower

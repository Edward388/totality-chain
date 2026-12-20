/-
  T330 piece 2122. found/Pnp2122 -- reading a high chunk of the skeleton table (route (a)-2, concrete
  checker H10 step (v), part (E6) F4): the last-toucher test compares high chunks hiR (Pnp2100), the wh
  bits at cPos psK m r + s. HiRAt copies the number register M onto the position register G + 3, pushes
  the constant bits ps (the register bits psK r), reads s bits into a junk register Jk (this moves the
  position on by s, FldAtS of Pnp1337), reads wh bits onto D, and clears G + 3 and Jk. hir_run: D ends
  with rdL xs k (binV (rA ps m) + s) wh acc, so with acc empty binV of D is hiR for m = binV m (hir_val);
  M and the two supplies are kept, the work registers end empty, every other register is kept, within
  64 (|m| + |ps| + s + wh + 1) steps.

  sum6, HiRAt, hir_run, hir_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2121
import found.Pnp2100
import found.Pnp1339

namespace Found.Pnp2122

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (CopyAt copy_run rA)
open Found.Pnp1343 (PushesAt pushes_run)
open Found.Pnp1337 (FldAtS fldS_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp2121 (gg)

theorem sum6 (M P s w a1 a2 a3 a4 a5 a6 : Nat) (h1 : a1 <= 7 * M + 2) (h2 : a2 <= P) (h3 : a3 <= 21 * s + 3 + 6 * (P + M))
    (h4 : a4 <= 21 * w + 3 + 6 * (P + M + s)) (h5 : a5 <= P + M + s + w + 1) (h6 : a6 <= s + 1) :
    a1 + (a2 + (a3 + (a4 + (a5 + a6)))) <= 64 * (M + P + s + w + 1) := by
  have t := Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add h4 (Nat.add_le_add h5 h6))))
  have e : 64 * (M + P + s + w + 1) = (7 * M + 2) + (P + ((21 * s + 3 + 6 * (P + M)) + ((21 * w + 3 + 6 * (P + M + s)) +
      ((P + M + s + w + 1) + (s + 1))))) + (44 * M + 50 * P + 35 * s + 42 * w + 54) := by lib_nat
  rw [e]
  exact Nat.le_trans t (Nat.le_add_right _ _)

structure HiRAt (q : List IIns) (o k Ss Sw G M Jk D e : Nat) (ps : List Bool) : Prop where
  cp : CopyAt q o M (G + 3) (G + 2) (o + 12)
  pu : PushesAt q (o + 12) (G + 3) ps
  f1 : FldAtS q (o + 12 + ps.length) k Ss G Jk
  f2 : FldAtS q (o + 37 + ps.length) k Sw G D
  c3 : ClrAt q (o + 62 + ps.length) (G + 3) (o + 63 + ps.length)
  cj : ClrAt q (o + 63 + ps.length) Jk e

theorem e25 (o a n : Nat) : o + a + n + 25 = o + (a + 25) + n := by lib_nat

theorem hir_run (xs : List (List Bool)) (q : List IIns) (o k Ss Sw G M Jk D e : Nat) (ps : List Bool)
    (he : HiRAt q o k Ss Sw G M Jk D e ps)
    (hM : forall j, 1 <= j -> j <= 4 -> Nat.beq M (G + j) = false)
    (hSs : forall j, 1 <= j -> j <= 4 -> Nat.beq Ss (G + j) = false)
    (hSw : forall j, 1 <= j -> j <= 4 -> Nat.beq Sw (G + j) = false)
    (hJk : forall j, 1 <= j -> j <= 4 -> Nat.beq Jk (G + j) = false)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false)
    (hMSs : Nat.beq M Ss = false) (hMSw : Nat.beq M Sw = false) (hMJk : Nat.beq M Jk = false) (hMD : Nat.beq M D = false)
    (hSsSw : Nat.beq Ss Sw = false) (hSsJk : Nat.beq Ss Jk = false) (hSsD : Nat.beq Ss D = false)
    (hSwJk : Nat.beq Sw Jk = false) (hSwD : Nat.beq Sw D = false) (hJkD : Nat.beq Jk D = false)
    (s wh : Nat) (m acc : List Bool) (x : Nat -> List Bool)
    (hm : x M = m) (hs : x Ss = onesL s) (hw : x Sw = onesL wh) (hj : x Jk = [])
    (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = []) (h4 : x (G + 4) = []) (hd : x D = acc) :
    Exists fun N => Exists fun y => N <= 64 * (m.length + ps.length + s + wh + 1) /\ IRuns xs q N o x e y /\
      y D = rdL xs k (binV (rA ps m) + s) wh acc /\ y M = m /\ y Ss = onesL s /\ y Sw = onesL wh /\ y Jk = [] /\
      y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = [] /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false ->
        Nat.beq i Ss = false -> Nat.beq i Sw = false -> Nat.beq i Jk = false -> Nat.beq i M = false -> y i = x i) := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u1 : 1 <= 4 := l4
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  have g32 : Nat.beq (G + 3) (G + 2) = false := gg G 3 2 (Nat.le_of_ble_eq_true rfl)
  have g31 : Nat.beq (G + 3) (G + 1) = false := gg G 3 1 (Nat.le_of_ble_eq_true rfl)
  have g43 : Nat.beq (G + 4) (G + 3) = false := gg G 4 3 (Nat.le_of_ble_eq_true rfl)
  -- 1: copy m onto the position register
  obtain ⟨N1, y1, b1, R1, a1, c1, t1, k1⟩ := copy_run xs q o M (G + 3) (G + 2) (o + 12) he.cp (hM 2 l2 u2) g32 (hM 3 l3 u3)
    (hcd' _ _ (hM 3 l3 u3)) (hcd' _ _ (hM 2 l2 u2)) m [] x hm h3 h2
  rw [Found.Pnp1294.app_nil2] at c1
  -- 2: push the register bits
  obtain ⟨y2, R2, p2, k2⟩ := pushes_run xs q (G + 3) ps (o + 12) y1 he.pu
  rw [c1] at p2
  have f2 : forall i, Nat.beq i (G + 3) = false -> Nat.beq i M = false -> Nat.beq i (G + 2) = false -> y2 i = x i :=
    fun i a b c => by rw [k2 i a, k1 i b a c]
  -- 3: s bits into the junk register
  obtain ⟨N3, y3, b3, R3, s3, z31, z32, v3, z34, d3, k3, n3⟩ := fldS_run xs q (o + 12 + ps.length) k Ss G Jk he.f1 hJk hSsJk hSs
    s (rA ps m) [] y2 (by rw [f2 Ss (hSs 3 l3 u3) (hcd' _ _ hMSs) (hSs 2 l2 u2)]; exact hs)
    (by rw [f2 (G + 1) (hcd' _ _ g31) (hcd' _ _ (hM 1 l1 u1)) (hcd' _ _ (gg G 2 1 (Nat.le_of_ble_eq_true rfl)))]; exact h1)
    (by rw [k2 (G + 2) (hcd' _ _ g32)]; exact t1) p2
    (by rw [f2 (G + 4) g43 (hcd' _ _ (hM 4 l4 u4)) (gg G 4 2 (Nat.le_of_ble_eq_true rfl))]; exact h4)
    (by rw [f2 Jk (hJk 3 l3 u3) (hcd' _ _ hMJk) (hJk 2 l2 u2)]; exact hj)
  rw [e25 o 12 ps.length] at R3
  -- 4: wh bits onto D
  obtain ⟨N4, y4, b4, R4, s4, z41, z42, v4, z44, d4, k4, n4⟩ := fldS_run xs q (o + 37 + ps.length) k Sw G D he.f2 hD hSwD hSw
    wh (y3 (G + 3)) acc y3
    (by rw [k3 Sw hSw hSwJk (hcd' _ _ hSsSw), f2 Sw (hSw 3 l3 u3) (hcd' _ _ hMSw) (hSw 2 l2 u2)]; exact hw)
    z31 z32 rfl z34
    (by rw [k3 D hD (hcd' _ _ hJkD) (hcd' _ _ hSsD), f2 D (hD 3 l3 u3) (hcd' _ _ hMD) (hD 2 l2 u2)]; exact hd)
  rw [e25 o 37 ps.length] at R4
  rw [v3] at d4
  -- 5, 6: clear the position and the junk
  obtain ⟨y5, R5, e5, k5⟩ := clr_run xs q (o + 62 + ps.length) (G + 3) (o + 63 + ps.length) he.c3 (y4 (G + 3)) y4 rfl
  have j5 : y5 Jk = rdL xs k (binV (rA ps m)) s [] := by
    rw [k5 Jk (hJk 3 l3 u3), k4 Jk hJk hJkD (hcd' _ _ hSwJk)]; exact d3
  obtain ⟨y6, R6, e6, k6⟩ := clr_run xs q (o + 63 + ps.length) Jk e he.cj (y5 Jk) y5 rfl
  have f6 : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false ->
      Nat.beq i Ss = false -> Nat.beq i Sw = false -> Nat.beq i Jk = false -> Nat.beq i M = false -> y6 i = x i :=
    fun i hG a b c d f => by
      rw [k6 i d, k5 i (hG 3 l3 u3), k4 i hG a c, k3 i hG d b, f2 i (hG 3 l3 u3) f (hG 2 l2 u2)]
  refine ⟨N1 + (ps.length + (N3 + (N4 + ((y4 (G + 3)).length + 1 + ((y5 Jk).length + 1))))), y6, ?_, ?_, ?_, ?_, ?_, ?_, e6,
    ?_, ?_, ?_, ?_, f6⟩
  · have h3' : N3 <= 21 * s + 3 + 6 * (ps.length + m.length) := by
      have a := Nat.le_trans (Nat.le_add_right N3 _) b3
      have b := Found.Pnp1343.ones_le_len (rA ps m)
      rw [Found.Pnp1343.len_rA'] at b
      exact Nat.le_trans a (Nat.add_le_add_left (Nat.mul_le_mul_left 6 b) _)
    have L3 : (y3 (G + 3)).length <= ps.length + m.length + s := by
      have b := n3
      rw [Found.Pnp1343.len_rA'] at b
      exact b
    have h4' : N4 <= 21 * wh + 3 + 6 * (ps.length + m.length + s) := by
      have a := Nat.le_trans (Nat.le_add_right N4 _) b4
      exact Nat.le_trans a (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (Nat.le_trans (Found.Pnp1343.ones_le_len _) L3)) _)
    have h5' : (y4 (G + 3)).length + 1 <= ps.length + m.length + s + wh + 1 :=
      Nat.add_le_add_right (Nat.le_trans n4 (Nat.add_le_add_right L3 wh)) 1
    have h6' : (y5 Jk).length + 1 <= s + 1 := by rw [j5, Found.Pnp1339.len_rdL]; exact Nat.le_refl _
    exact sum6 m.length ps.length s wh _ _ _ _ _ _ b1 (Nat.le_refl _) h3' h4' h5' h6'
  · exact iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q N3 _ _ _ _ _ _ _ R3
      (iruns_seq xs q N4 _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 R6))))
  · rw [k6 D (hcd' _ _ hJkD), k5 D (hD 3 l3 u3)]; exact d4
  · rw [k6 M hMJk, k5 M (hM 3 l3 u3), k4 M hM hMD hMSw, k3 M hM hMJk hMSs, k2 M (hM 3 l3 u3)]; exact a1
  · rw [k6 Ss hSsJk, k5 Ss (hSs 3 l3 u3), k4 Ss hSs hSsD hSsSw]; exact s3
  · rw [k6 Sw hSwJk, k5 Sw (hSw 3 l3 u3)]; exact s4
  · rw [k6 (G + 1) (hcd' _ _ (hJk 1 l1 u1)), k5 (G + 1) (hcd' _ _ g31)]; exact z41
  · rw [k6 (G + 2) (hcd' _ _ (hJk 2 l2 u2)), k5 (G + 2) (hcd' _ _ g32)]; exact z42
  · rw [k6 (G + 3) (hcd' _ _ (hJk 3 l3 u3))]; exact e5
  · rw [k6 (G + 4) (hcd' _ _ (hJk 4 l4 u4)), k5 (G + 4) g43]; exact z44

theorem hir_val (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s wh r : Nat) (m : List Bool) :
    binV (rdL xs k (binV (rA (psK r) m) + s) wh []) = Found.Pnp2100.hiR xs k psK s wh r (binV m) := by
  show binV (rdL xs k (binV (rA (psK r) m) + s) wh []) = binV (rdL xs k (Found.Pnp1415.cPos psK (binV m) r + s) wh [])
  rw [Found.Pnp1415.cPos_rA psK r m]

end Found.Pnp2122

#print axioms Found.Pnp2122.sum6
#print axioms Found.Pnp2122.e25
#print axioms Found.Pnp2122.hir_run
#print axioms Found.Pnp2122.hir_val

/-
  T330 piece 1148. found/Pnp1148 -- the range check of one record with a potential bound (route
  (a)-2, PNP_MAP note 91 (d): Pnp1046 with the walk of Pnp1147; the potential of a record is
  18 ones (i) + |j| + |c|: the clears of j and c at the start of a record cost their lengths, the
  rest of the record costs costP p1 + 11 w + 21 plus the drop of 6 ones (i), and j and c grow by at
  most that many steps (Pnp1016), so a passing record costs at most
  cOk p1 w = 3 (costP p1 + 11 w + 21) + 7 w + 4 plus the drop of the potential, and a failing one
  at most 7 w + 4 + costP P + 11 |P| + 12 plus the starting potential; no bound J and no bound S on
  the lengths of j and c).

  cOk; dropJ, skA, okArith, badArith: the arithmetic. skip_restP, rb_preP, rb_okP, rb_badP.
    * cOk, dropJ, skA, okArith, badArith, skip_restP, rb_preP, rb_okP, rb_badP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1046
import found.Pnp1147

namespace Found.Pnp1148

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp822 (encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp804 (IIncChain)
open Found.Pnp810 (trs)
open Found.Pnp819 (iinc_chainA)
open Found.Pnp831 (beq_symm)
open Found.Pnp850 (dup_run)
open Found.Pnp861 (clr_run)
open Found.Pnp966 (RBodyAt)
open Found.Pnp9 (pow2)
open Found.Pnp847 (costP)
open Found.Pnp1045 (nle ones_J walk_inB walk_outB)

open Found.Pnp819 (ones)
open Found.Pnp1142 (pot2)

def cOk (p1 : List IIns) (w : Nat) : Nat := 3 * (costP p1 + 11 * w + 21) + 7 * w + 4

theorem dropJ (N a b C c0 z : Nat) (hz : z = 0) (h : N + (a + b) <= C + (c0 + 6 * z)) : N + a <= C + c0 := by
  rw [hz] at h
  have e : C + (c0 + 6 * 0) = C + c0 := by lib_nat
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right (N + a) b) (Nat.le_of_eq (Nat.add_assoc N a b)))
    (Nat.le_trans h (Nat.le_of_eq e))

theorem skA (N1 N2 o0 o1 o2 m : Nat) (c1 : N1 + o1 <= 9 * 1 + o0) (b2 : N2 + o2 <= 1 + m * 11 + o1) :
    1 + N1 + 1 + N2 + o2 <= 1 + (m + 1) * 11 + o0 := by
  have p := pot2 N1 N2 _ _ _ _ _ c1 b2
  rw [show 1 + N1 + 1 + N2 + o2 = 2 + (N1 + N2 + o2) by lib_nat, show 1 + (m + 1) * 11 + o0 = 2 + (9 * 1 + (1 + m * 11) + o0) by lib_nat]
  exact Nat.add_le_add_left p 2

theorem okArith (N1 N2 N3 N4 C w mm p1l lj0 lc0 o0 o2 o3 o4 lj lc : Nat) (h1 : N1 <= lj0 + lc0 + 7 * w + 4)
    (h2 : N2 + 6 * o2 <= C + p1l * 11 + 2 + 6 * o0) (h3 : N3 + 6 * o3 <= 1 + mm * 11 + 6 * o2)
    (h4 : N4 + 6 * o4 <= 9 * 2 + 6 * o3) (hw : w = p1l + mm) (hj : lj <= N2 + N3 + N4) (hc : lc <= N2 + N3 + N4) :
    N1 + N2 + N3 + N4 + (18 * o4 + lj + lc) <= 3 * (C + 11 * w + 21) + 7 * w + 4 + (18 * o0 + lj0 + lc0) := by
  have s1 := pot2 N2 N3 _ _ _ _ _ h2 h3
  have s2 := pot2 (N2 + N3) N4 _ _ _ _ _ s1 h4
  have eK : C + p1l * 11 + 2 + (1 + mm * 11) + 9 * 2 = C + 11 * w + 21 := by rw [hw]; lib_nat
  rw [eK] at s2
  have s3 : N2 + N3 + N4 + 18 * o4 + lj + lc <= 3 * (C + 11 * w + 21) + 18 * o0 := by
    have t1 : N2 + N3 + N4 + 18 * o4 + lj + lc <= N2 + N3 + N4 + 18 * o4 + (N2 + N3 + N4) + (N2 + N3 + N4) :=
      Nat.add_le_add (Nat.add_le_add_left hj _) hc
    have t2 : 3 * (N2 + N3 + N4 + 6 * o4) <= 3 * (C + 11 * w + 21 + 6 * o0) := Nat.mul_le_mul_left 3 s2
    have e1 : N2 + N3 + N4 + 18 * o4 + (N2 + N3 + N4) + (N2 + N3 + N4) = 3 * (N2 + N3 + N4 + 6 * o4) := by lib_nat
    have e2 : 3 * (C + 11 * w + 21 + 6 * o0) = 3 * (C + 11 * w + 21) + 18 * o0 := by lib_nat
    rw [e1] at t1; rw [e2] at t2; exact Nat.le_trans t1 t2
  have e3 : N1 + N2 + N3 + N4 + (18 * o4 + lj + lc) = N1 + (N2 + N3 + N4 + 18 * o4 + lj + lc) := by lib_nat
  have e4 : 3 * (C + 11 * w + 21) + 7 * w + 4 + (18 * o0 + lj0 + lc0) =
      (lj0 + lc0 + 7 * w + 4) + (3 * (C + 11 * w + 21) + 18 * o0) := by lib_nat
  rw [e3, e4]; exact Nat.add_le_add h1 s3

theorem badArith (N1 N2 lj lc w C l o0 z : Nat) (hz : z = 0) (h1 : N1 <= lj + lc + 7 * w + 4)
    (h2 : N2 <= C + l * 11 + 12 + (6 * o0 + 6 * z)) :
    N1 + N2 <= 7 * w + 4 + (C + l * 11 + 12) + (18 * o0 + lj + lc) := by
  rw [hz] at h2
  have e : 7 * w + 4 + (C + l * 11 + 12) + (18 * o0 + lj + lc) =
      (lj + lc + 7 * w + 4) + (C + l * 11 + 12 + (6 * o0 + 6 * 0)) + 12 * o0 := by lib_nat
  rw [e]; exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_add_right _ _)

theorem skip_restP (xs : List (List Bool)) (q : List IIns) (i t W R D : Nat)
    (pr : inthI q R = some (.base (.pop W D (R + 1) (R + 1)))) (ir : IIncChain q (R + 1) i t 1)
    (jr : inthI q (R + 8) = some (.base (.jmp R))) (hit : Nat.beq i t = false)
    (hWi : Nat.beq W i = false) (hWt : Nat.beq W t = false) :
    forall (m pos : Nat) (x : Nat -> List Bool), x W = trs m -> binV (x i) = pos -> x t = [] ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= 1 + m * 11 + 6 * ones (x i) /\ IRuns xs q N R x D y /\
        binV (y i) = pos + m /\ y t = [] /\ y W = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r W = false -> y r = x r
  | 0, pos, x, hW, hx, ht => ⟨1, x, Nat.le_of_eq (by lib_nat), irun1_pop_nil xs q R W D (R + 1) (R + 1) pr x hW, hx, ht, hW,
      fun _ _ _ _ => rfl⟩
  | m + 1, pos, x, hW, hx, ht => by
    have r0 := irun1_pop_cons xs q R W D (R + 1) (R + 1) pr x true (trs m) hW
    let x1 := upd x W (trs m)
    have kx : forall r, Nat.beq r W = false -> x1 r = x r := fun r hr => upd_other x W r _ hr
    have x1t : x1 t = [] := (kx t (beq_symm W t hWt)).trans ht
    obtain ⟨N1, y1, c1, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 (R + 1) (x1 i) x1 ir rfl x1t
    rw [kx i (beq_symm W i hWi)] at c1
    have r2 := irun1_jmp xs q (R + 8) R jr y1
    have y1W : y1 W = trs m := (k1 W hWi hWt).trans (upd_same x W _)
    have y1i : binV (y1 i) = pos + 1 := by rw [i1, kx i (beq_symm W i hWi), hx]
    obtain ⟨N2, y2, b2, R2, i2, t2, w2, k2⟩ := skip_restP xs q i t W R D pr ir jr hit hWi hWt m (pos + 1) y1 y1W y1i t1
    refine ⟨1 + N1 + 1 + N2, y2, skA N1 N2 _ _ _ m c1 b2, iruns_seq xs q _ N2 R R D x y1 y2 (iruns_seq xs q _ 1 R (R + 8) R x y1 y1
      (iruns_seq xs q 1 N1 R (R + 1) (R + 8) x x1 y1 r0 R1) r2) R2, ?_, t2, w2, fun r ri rt rW => ?_⟩
    · rw [i2]; show pos + 1 + m = pos + (m + 1)
      rw [Nat.add_assoc, Nat.add_comm 1 m]
    · rw [k2 r ri rt rW, k1 r ri rt]; exact kx r rW

section
variable (xs : List (List Bool)) (q : List IIns) (o k i k2 j c t W a E X A B Pp Pq Pj Pr R D Done Bad : Nat)
  (h : RBodyAt q o k i k2 j c t W a E X A B Pp Pq Pj Pr R D Done Bad)
  (hjc : Nat.beq j c = false) (htc : Nat.beq t c = false) (hjt : Nat.beq j t = false)
  (hij : Nat.beq i j = false) (hic : Nat.beq i c = false) (hit : Nat.beq i t = false)
  (hWi : Nat.beq W i = false) (hWj : Nat.beq W j = false) (hWc : Nat.beq W c = false) (hWt : Nat.beq W t = false)
  (haW : Nat.beq a W = false) (hac : Nat.beq a c = false) (haj : Nat.beq a j = false)
  (hai : Nat.beq a i = false) (hat : Nat.beq a t = false)

include h hjc hWj hWc haW hac haj in
/-- Clear j and c and copy w ones into W, within |j| + |c| + 7 w + 4 steps. -/
theorem rb_preP (w : Nat) (x : Nat -> List Bool) (ha : x a = trs w) (hW : x W = [])
    :
    Exists fun N => Exists fun y => N <= (x j).length + (x c).length + 7 * w + 4 /\ IRuns xs q N o x (o + 9) y /\ y j = [] /\
      y W = trs w /\ y a = trs w /\ y c = [] /\
      forall r, Nat.beq r j = false -> Nat.beq r W = false -> Nat.beq r c = false -> y r = x r := by
  obtain ⟨y1, R1, j1, k1⟩ := clr_run xs q o j (o + 1) h.cj (x j) x rfl
  obtain ⟨y0, R0, c0, k0⟩ := clr_run xs q (o + 1) c (o + 2) h.cc (y1 c) y1 rfl
  obtain ⟨y2, R2, a2, W2, c2, k2⟩ := dup_run xs q (o + 2) a W c h.du haW hac hWc w y0
    (by rw [k0 a hac, k1 a haj]; exact ha) c0
  have e9 : o + 2 + 7 = o + 9 := Nat.add_assoc o 2 7
  rw [e9] at R2
  have y1c : y1 c = x c := k1 c (beq_symm j c hjc)
  refine ⟨(x j).length + 1 + ((y1 c).length + 1) + (7 * w + 2), y2, ?_,
    iruns_seq xs q _ _ o (o + 2) (o + 9) x y0 y2 (iruns_seq xs q _ _ o (o + 1) (o + 2) x y1 y0 R1 R0) R2,
    ?_, ?_, a2, c2, fun r rj rW rc => ?_⟩
  · rw [y1c]; exact Nat.le_of_eq (by lib_nat)
  · rw [k2 j (beq_symm a j haj) (beq_symm W j hWj) hjc, k0 j hjc]; exact j1
  · rw [W2, k0 W hWc, k1 W hWj, hW]; exact Found.Pnp785.app_nil' _
  · cases e : Nat.beq r a with
    | true =>
      have ra : r = a := Nat.eq_of_beq_eq_true e
      rw [ra, a2, ← ha]
    | false => rw [k2 r e rW rc, k0 r rc, k1 r rj]

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat in
theorem rb_okP (s : List Bool) (p1 : List IIns) (ins : IIns) (p2 : List IIns) (w mm pos : Nat)
    (x : Nat -> List Bool)
    (hk2 : nthS xs k2 = some (encP (p1 ++ ins :: p2) s)) (hw : w = p1.length + mm)
    (hx : binV (x i) = pos) (ht : x t = []) (ha : x a = trs w) (hW : x W = [])
    (ho : forall e, e < p1.length -> strAt xs k (pos + e) = some true) (hf : strAt xs k (pos + p1.length) = some false) :
    Exists fun N => Exists fun y =>
      N + (18 * ones (y i) + (y j).length + (y c).length) <= cOk p1 w + (18 * ones (x i) + (x j).length + (x c).length) /\
      IRuns xs q N o x Done y /\ binV (y i) = pos + (w + 2) /\ y t = [] /\ y W = [] /\ y a = trs w /\
      forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false -> Nat.beq r t = false ->
        Nat.beq r W = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, j1, W1, a1, c1, k1⟩ := rb_preP xs q o k i k2 j c t W a E X A B Pp Pq Pj Pr R D Done Bad h
    hjc hWj hWc haW hac haj w x ha hW
  have y1i' : y1 i = x i := k1 i hij (beq_symm W i hWi) hic
  have y1i : binV (y1 i) = pos := by rw [y1i']; exact hx
  have y1t : y1 t = [] := by rw [k1 t (beq_symm j t hjt) (beq_symm W t hWt) htc]; exact ht
  obtain ⟨N2, y2, b2, R2, i2, w2, t2, k2'⟩ := Found.Pnp1147.walk_inP xs q (o + 9) k i k2 j c t W E X A B Pp Pq Pj Pr R Bad h.wk
    hjc htc hjt hij hic hit hWi hWj hWc hWt s p2 ins mm p1 [] pos y1 hk2 (by rw [j1]; rfl) y1t y1i
    (by rw [W1, hw]) ho hf
  have b2' := dropJ N2 _ _ _ _ (ones (y1 j)) (by rw [j1]; rfl) b2
  obtain ⟨N3, y3, b3, R3, i3, t3, w3, k3⟩ := skip_restP xs q i t W R D h.pr h.ir h.jr hit hWi hWt mm
    (pos + p1.length) y2 w2 i2 t2
  obtain ⟨N4, y4, c4, R4, i4, t4, k4⟩ := iinc_chainA xs q i t hit 2 D (y3 i) y3 h.id rfl t3
  have e14 : D + 7 * 2 = Done := h.ex.symm
  rw [e14] at R4
  have fr : forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false -> Nat.beq r t = false ->
      Nat.beq r W = false -> y4 r = y1 r := fun r ri rj rc rt rW => by
    rw [k4 r ri rt, k3 r ri rt rW, k2' r ri rj rc rt rW]
  have R234 := iruns_seq xs q (N2 + N3) N4 (o + 9) D Done y1 y3 y4
    (iruns_seq xs q N2 N3 (o + 9) R D y1 y2 y3 R2 R3) R4
  have lj : (y4 j).length <= N2 + N3 + N4 := by
    have e := Found.Pnp1016.iruns_len xs q _ _ _ _ _ R234 j
    rw [j1] at e
    exact Nat.le_trans e (Nat.le_of_eq (Nat.zero_add _))
  have lc : (y4 c).length <= N2 + N3 + N4 := by
    have e := Found.Pnp1016.iruns_len xs q _ _ _ _ _ R234 c
    rw [c1] at e
    exact Nat.le_trans e (Nat.le_of_eq (Nat.zero_add _))
  rw [y1i'] at b2'
  refine ⟨N1 + N2 + N3 + N4, y4, ?_, iruns_seq xs q _ N4 o D Done x y3 y4 (iruns_seq xs q _ N3 o R D x y2 y3
    (iruns_seq xs q N1 N2 o (o + 9) R x y1 y2 R1 R2) R3) R4, ?_, t4, ?_, ?_, ?_⟩
  · show _ <= 3 * (costP p1 + 11 * w + 21) + 7 * w + 4 + _
    exact okArith N1 N2 N3 N4 (costP p1) w mm p1.length _ _ _ _ _ _ _ _ b1 b2' b3 c4 hw lj lc
  · rw [i4, i3, hw]
    show pos + p1.length + mm + 2 = pos + (p1.length + mm + 2)
    lib_nat
  · rw [k4 W hWi hWt, w3]
  · rw [fr a hai haj hac hat haW]; exact a1
  · intro r ri rj rc rt rW
    rw [fr r ri rj rc rt rW]; exact k1 r rj rW rc

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj in
theorem rb_badP (s : List Bool) (P : List IIns) (w pos : Nat) (x : Nat -> List Bool)
    (hk2 : nthS xs k2 = some (encP P s)) (hx : binV (x i) = pos) (ht : x t = []) (ha : x a = trs w)
    (hW : x W = []) (ho : forall e, e < P.length -> strAt xs k (pos + e) = some true) :
    Exists fun N => Exists fun y =>
      N <= 7 * w + 4 + (costP P + P.length * 11 + 12) + (18 * ones (x i) + (x j).length + (x c).length) /\
        IRuns xs q N o x Bad y := by
  obtain ⟨N1, y1, b1, R1, j1, W1, _, _, k1⟩ := rb_preP xs q o k i k2 j c t W a E X A B Pp Pq Pj Pr R D Done Bad h
    hjc hWj hWc haW hac haj w x ha hW
  have y1i' : y1 i = x i := k1 i hij (beq_symm W i hWi) hic
  have y1i : binV (y1 i) = pos := by rw [y1i']; exact hx
  have y1t : y1 t = [] := by rw [k1 t (beq_symm j t hjt) (beq_symm W t hWt) htc]; exact ht
  obtain ⟨N2, y2, b2, R2⟩ := Found.Pnp1147.walk_outP xs q (o + 9) k i k2 j c t W E X A B Pp Pq Pj Pr R Bad h.wk
    hjc htc hjt hij hic hit hWi hWj hWc hWt s P [] pos w y1 hk2 (by rw [j1]; rfl) y1t y1i W1 ho
  rw [y1i'] at b2
  exact ⟨N1 + N2, y2, badArith N1 N2 _ _ w _ _ _ (ones (y1 j)) (by rw [j1]; rfl) b1 b2,
    iruns_seq xs q N1 N2 o (o + 9) Bad x y1 y2 R1 R2⟩

end

end Found.Pnp1148

#print axioms Found.Pnp1148.dropJ
#print axioms Found.Pnp1148.skA
#print axioms Found.Pnp1148.okArith
#print axioms Found.Pnp1148.badArith
#print axioms Found.Pnp1148.skip_restP
#print axioms Found.Pnp1148.rb_preP
#print axioms Found.Pnp1148.rb_okP
#print axioms Found.Pnp1148.rb_badP

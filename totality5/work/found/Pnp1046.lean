/-
  T330 piece 1046. found/Pnp1046 -- the range check of one record within a step bound (route (a)-2,
  route R1, the time count (viii): Pnp966 with the costs of the clears (Pnp861), the copy (Pnp850),
  the program walk (Pnp1045) and the INC chains (Pnp819); when the record position plus the field
  width stays below pow2 J, the program code is shorter than pow2 J and the cleared registers have
  at most S bits, one record costs at most 2 S + 7 w + costP p1 + w (11 + 18 J) + 25 + 6 J steps).

  skip_restB: skip_rest with N <= 1 + m (11 + 6 J). rb_preB: rb_pre with N <= 2 S + 7 w + 4.
  rb_okB, rb_badB: rb_ok and rb_bad with the step bounds; after a passing record the registers j and c
  hold at most costP p1 + w (11 + 18 J) + 21 + 6 J bits (Pnp1016: they start empty after the clears).
    * skip_restB, rb_preB, rb_okB, rb_badB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp966
import found.Pnp1045
import found.Pnp1016

namespace Found.Pnp1046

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

theorem skip_restB (xs : List (List Bool)) (q : List IIns) (i t W R D J : Nat)
    (pr : inthI q R = some (.base (.pop W D (R + 1) (R + 1)))) (ir : IIncChain q (R + 1) i t 1)
    (jr : inthI q (R + 8) = some (.base (.jmp R))) (hit : Nat.beq i t = false)
    (hWi : Nat.beq W i = false) (hWt : Nat.beq W t = false) :
    forall (m pos : Nat) (x : Nat -> List Bool), x W = trs m -> binV (x i) = pos -> x t = [] -> pos + m < pow2 J ->
      Exists fun N => Exists fun y => N <= 1 + m * (11 + 6 * J) /\ IRuns xs q N R x D y /\ binV (y i) = pos + m /\
        y t = [] /\ y W = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r W = false -> y r = x r
  | 0, pos, x, hW, hx, ht, _ => ⟨1, x, Nat.le_add_right 1 _, irun1_pop_nil xs q R W D (R + 1) (R + 1) pr x hW, hx, ht, hW,
      fun _ _ _ _ => rfl⟩
  | m + 1, pos, x, hW, hx, ht, hJ => by
    have r0 := irun1_pop_cons xs q R W D (R + 1) (R + 1) pr x true (trs m) hW
    let x1 := upd x W (trs m)
    have kx : forall r, Nat.beq r W = false -> x1 r = x r := fun r hr => upd_other x W r _ hr
    have x1t : x1 t = [] := (kx t (beq_symm W t hWt)).trans ht
    obtain ⟨N1, y1, c1, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 (R + 1) (x1 i) x1 ir rfl x1t
    have b1 : N1 <= 9 * 1 + 6 * J := Nat.le_trans (nle _ _ _ c1) (Nat.add_le_add_left (ones_J _ J
      (by rw [kx i (beq_symm W i hWi), hx]; exact Nat.lt_of_le_of_lt (Nat.le_add_right pos (m + 1)) hJ)) _)
    have r2 := irun1_jmp xs q (R + 8) R jr y1
    have y1W : y1 W = trs m := (k1 W hWi hWt).trans (upd_same x W _)
    have y1i : binV (y1 i) = pos + 1 := by rw [i1, kx i (beq_symm W i hWi), hx]
    have hJ' : pos + 1 + m < pow2 J := by rw [Nat.add_assoc, Nat.add_comm 1 m]; exact hJ
    obtain ⟨N2, y2, b2, R2, i2, t2, w2, k2⟩ := skip_restB xs q i t W R D J pr ir jr hit hWi hWt m (pos + 1) y1 y1W y1i t1 hJ'
    refine ⟨1 + N1 + 1 + N2, y2, ?_, iruns_seq xs q _ N2 R R D x y1 y2 (iruns_seq xs q _ 1 R (R + 8) R x y1 y1
      (iruns_seq xs q 1 N1 R (R + 1) (R + 8) x x1 y1 r0 R1) r2) R2, ?_, t2, w2, fun r ri rt rW => ?_⟩
    · refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left b1 1) 1) b2) (Nat.le_of_eq ?_)
      show 1 + (9 * 1 + 6 * J) + 1 + (1 + m * (11 + 6 * J)) = 1 + (m + 1) * (11 + 6 * J)
      lib_nat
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
/-- Clear j and c and copy w ones into W, within 2 S + 7 w + 4 steps. -/
theorem rb_preB (S w : Nat) (x : Nat -> List Bool) (ha : x a = trs w) (hW : x W = [])
    (hjS : (x j).length <= S) (hcS : (x c).length <= S) :
    Exists fun N => Exists fun y => N <= 2 * S + 7 * w + 4 /\ IRuns xs q N o x (o + 9) y /\ y j = [] /\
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
  · rw [y1c]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.succ_le_succ hjS) (Nat.succ_le_succ hcS)) _)
      (Nat.le_of_eq ?_)
    show S + 1 + (S + 1) + (7 * w + 2) = 2 * S + 7 * w + 4
    lib_nat
  · rw [k2 j (beq_symm a j haj) (beq_symm W j hWj) hjc, k0 j hjc]; exact j1
  · rw [W2, k0 W hWc, k1 W hWj, hW]; exact Found.Pnp785.app_nil' _
  · cases e : Nat.beq r a with
    | true =>
      have ra : r = a := Nat.eq_of_beq_eq_true e
      rw [ra, a2, ← ha]
    | false => rw [k2 r e rW rc, k0 r rc, k1 r rj]

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj hai hat in
theorem rb_okB (J S : Nat) (s : List Bool) (p1 : List IIns) (ins : IIns) (p2 : List IIns) (w mm pos : Nat)
    (x : Nat -> List Bool)
    (hk2 : nthS xs k2 = some (encP (p1 ++ ins :: p2) s)) (hw : w = p1.length + mm)
    (hx : binV (x i) = pos) (ht : x t = []) (ha : x a = trs w) (hW : x W = [])
    (ho : forall e, e < p1.length -> strAt xs k (pos + e) = some true) (hf : strAt xs k (pos + p1.length) = some false)
    (hjS : (x j).length <= S) (hcS : (x c).length <= S) (hJ : pos + w < pow2 J)
    (hC : (encP (p1 ++ ins :: p2) s).length < pow2 J) :
    Exists fun N => Exists fun y => N <= 2 * S + 7 * w + costP p1 + w * (11 + 18 * J) + (25 + 6 * J) /\
      IRuns xs q N o x Done y /\ binV (y i) = pos + (w + 2) /\ y t = [] /\ y W = [] /\ y a = trs w /\
      (y j).length <= costP p1 + w * (11 + 18 * J) + (21 + 6 * J) /\
      (y c).length <= costP p1 + w * (11 + 18 * J) + (21 + 6 * J) /\
      forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false -> Nat.beq r t = false ->
        Nat.beq r W = false -> y r = x r := by
  have hJ' : pos + (p1.length + mm) < pow2 J := by rw [← hw]; exact hJ
  obtain ⟨N1, y1, b1, R1, j1, W1, a1, c1, k1⟩ := rb_preB xs q o k i k2 j c t W a E X A B Pp Pq Pj Pr R D Done Bad h
    hjc hWj hWc haW hac haj S w x ha hW hjS hcS
  have y1i : binV (y1 i) = pos := by rw [k1 i hij (beq_symm W i hWi) hic]; exact hx
  have y1t : y1 t = [] := by rw [k1 t (beq_symm j t hjt) (beq_symm W t hWt) htc]; exact ht
  obtain ⟨N2, y2, b2, R2, i2, w2, t2, k2'⟩ := walk_inB xs q (o + 9) k i k2 j c t W E X A B Pp Pq Pj Pr R Bad h.wk
    hjc htc hjt hij hic hit hWi hWj hWc hWt J s p2 ins mm p1 [] pos y1 hk2 (by rw [j1]; rfl) y1t y1i
    (by rw [W1, hw]) ho hf (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ mm) pos) hJ') hC
  obtain ⟨N3, y3, b3, R3, i3, t3, w3, k3⟩ := skip_restB xs q i t W R D J h.pr h.ir h.jr hit hWi hWt mm
    (pos + p1.length) y2 w2 i2 t2 (by rw [Nat.add_assoc]; exact hJ')
  obtain ⟨N4, y4, c4, R4, i4, t4, k4⟩ := iinc_chainA xs q i t hit 2 D (y3 i) y3 h.id rfl t3
  have b4 : N4 <= 9 * 2 + 6 * J := Nat.le_trans (nle _ _ _ c4)
    (Nat.add_le_add_left (ones_J _ J (by rw [i3, Nat.add_assoc]; exact hJ')) _)
  have e14 : D + 7 * 2 = Done := h.ex.symm
  rw [e14] at R4
  have fr : forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false -> Nat.beq r t = false ->
      Nat.beq r W = false -> y4 r = y1 r := fun r ri rj rc rt rW => by
    rw [k4 r ri rt, k3 r ri rt rW, k2' r ri rj rc rt rW]
  have m6 : mm * (11 + 6 * J) <= mm * (11 + 18 * J) :=
    Nat.mul_le_mul_left mm (Nat.add_le_add_left (Nat.mul_le_mul_right J (Nat.le_of_ble_eq_true rfl)) 11)
  have R234 := iruns_seq xs q (N2 + N3) N4 (o + 9) D Done y1 y3 y4
    (iruns_seq xs q N2 N3 (o + 9) R D y1 y2 y3 R2 R3) R4
  have bs : N2 + N3 + N4 <= costP p1 + w * (11 + 18 * J) + (21 + 6 * J) := by
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add b2 (Nat.le_trans b3 (Nat.add_le_add_left m6 1))) b4)
      (Nat.le_of_eq ?_)
    rw [hw]
    show costP p1 + p1.length * (11 + 18 * J) + 2 + (1 + mm * (11 + 18 * J)) + (9 * 2 + 6 * J) =
      costP p1 + (p1.length + mm) * (11 + 18 * J) + (21 + 6 * J)
    lib_nat
  have lj : (y4 j).length <= costP p1 + w * (11 + 18 * J) + (21 + 6 * J) := by
    have e := Found.Pnp1016.iruns_len xs q _ _ _ _ _ R234 j
    rw [j1] at e
    exact Nat.le_trans e (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) bs)
  have lc : (y4 c).length <= costP p1 + w * (11 + 18 * J) + (21 + 6 * J) := by
    have e := Found.Pnp1016.iruns_len xs q _ _ _ _ _ R234 c
    rw [c1] at e
    exact Nat.le_trans e (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) bs)
  refine ⟨N1 + N2 + N3 + N4, y4, ?_, iruns_seq xs q _ N4 o D Done x y3 y4 (iruns_seq xs q _ N3 o R D x y2 y3
    (iruns_seq xs q N1 N2 o (o + 9) R x y1 y2 R1 R2) R3) R4, ?_, t4, ?_, ?_, lj, lc, ?_⟩
  · refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2)
      (Nat.le_trans b3 (Nat.add_le_add_left m6 1))) b4) (Nat.le_of_eq ?_)
    rw [hw]
    show 2 * S + 7 * (p1.length + mm) + 4 + (costP p1 + p1.length * (11 + 18 * J) + 2) +
        (1 + mm * (11 + 18 * J)) + (9 * 2 + 6 * J) =
      2 * S + 7 * (p1.length + mm) + costP p1 + (p1.length + mm) * (11 + 18 * J) + (25 + 6 * J)
    lib_nat
  · rw [i4, i3, hw]
    show pos + p1.length + mm + 2 = pos + (p1.length + mm + 2)
    lib_nat
  · rw [k4 W hWi hWt, w3]
  · rw [fr a hai haj hac hat haW]; exact a1
  · intro r ri rj rc rt rW
    rw [fr r ri rj rc rt rW]; exact k1 r rj rW rc

include h hjc htc hjt hij hic hit hWi hWj hWc hWt haW hac haj in
theorem rb_badB (J S : Nat) (s : List Bool) (P : List IIns) (w pos : Nat) (x : Nat -> List Bool)
    (hk2 : nthS xs k2 = some (encP P s)) (hx : binV (x i) = pos) (ht : x t = []) (ha : x a = trs w)
    (hW : x W = []) (ho : forall e, e < P.length -> strAt xs k (pos + e) = some true)
    (hjS : (x j).length <= S) (hcS : (x c).length <= S) (hJ : pos + P.length < pow2 J)
    (hC : (encP P s).length < pow2 J) :
    Exists fun N => Exists fun y =>
      N <= 2 * S + 7 * w + 4 + (costP P + P.length * (11 + 18 * J) + (12 + 6 * J)) /\ IRuns xs q N o x Bad y := by
  obtain ⟨N1, y1, b1, R1, j1, W1, _, _, k1⟩ := rb_preB xs q o k i k2 j c t W a E X A B Pp Pq Pj Pr R D Done Bad h
    hjc hWj hWc haW hac haj S w x ha hW hjS hcS
  have y1i : binV (y1 i) = pos := by rw [k1 i hij (beq_symm W i hWi) hic]; exact hx
  have y1t : y1 t = [] := by rw [k1 t (beq_symm j t hjt) (beq_symm W t hWt) htc]; exact ht
  obtain ⟨N2, y2, b2, R2⟩ := walk_outB xs q (o + 9) k i k2 j c t W E X A B Pp Pq Pj Pr R Bad h.wk
    hjc htc hjt hij hic hit hWi hWj hWc hWt J s P [] pos w y1 hk2 (by rw [j1]; rfl) y1t y1i W1 ho hJ hC
  exact ⟨N1 + N2, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 o (o + 9) Bad x y1 y2 R1 R2⟩

end

end Found.Pnp1046

#print axioms Found.Pnp1046.skip_restB
#print axioms Found.Pnp1046.rb_preB
#print axioms Found.Pnp1046.rb_okB
#print axioms Found.Pnp1046.rb_badB

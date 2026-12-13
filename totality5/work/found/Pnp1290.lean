/-
  T330 piece 1290. found/Pnp1290 -- moving a binary position by a unary multiple (route (a)-2, step
  (viii), part (b2), PNP_MAP note 91 progress 38: the gadget AdvAt q o j W W2 p t sits at o in an
  indexed program. With J ones in j, w ones in W, W2 and t empty and p holding l, it adds w to the
  binary position in p J times (the inner loop moves W to W2 adding one per bit, adv_in; the restore
  loop moves W2 back, adv_mv), ending at o + 15 with j empty, W, W2, t as before and binV p grown by
  J w, within J (w (6 B + 6) + 3 w + 4) + 1 steps for any B >= |l| + J w (adv_run); other registers
  are kept. So the checker reaches slot j of a table of fixed width w).

  AdvAt, Keep5; e3, e_in, e_inL, e_add1, e_ones, adv_in, e_mv, e_u, adv_mv, e_out, e_Jw, e_bv, adv_run.
    * AdvAt; adv_in, adv_mv, adv_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1289

namespace Found.Pnp1290

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL lead incL binV_inc Keep)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp804 (lead_le len_incL)

structure AdvAt (q : List IIns) (o j W W2 p t : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop j (o + 15) (o + 1) (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.pop W (o + 11) (o + 2) (o + 2)))
  i2 : inthI q (o + 2) = some (.base (.push W2 true))
  inc : IIncAt q (o + 3) p t
  i10 : inthI q (o + 10) = some (.base (.jmp (o + 1)))
  i11 : inthI q (o + 11) = some (.base (.pop W2 (o + 14) (o + 12) (o + 12)))
  i12 : inthI q (o + 12) = some (.base (.push W true))
  i13 : inthI q (o + 13) = some (.base (.jmp (o + 11)))
  i14 : inthI q (o + 14) = some (.base (.jmp o))

/-- Registers other than the five used are kept. -/
def Keep5 (a b c d e : Nat) (x y : Nat -> List Bool) : Prop :=
  forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i c = false -> Nat.beq i d = false ->
    Nat.beq i e = false -> y i = x i

theorem e3 (o : Nat) : o + 3 + 7 = o + 10 := rfl

theorem e_in (w B L N : Nat) (h : L <= 6 * B + 6) (hN : N <= w * (6 * B + 6) + 1) :
    L + N <= (w + 1) * (6 * B + 6) + 1 := by
  have e : (w + 1) * (6 * B + 6) + 1 = (6 * B + 6) + (w * (6 * B + 6) + 1) := by lib_nat
  rw [e]; exact Nat.add_le_add h hN

theorem e_inL (L : Nat) : 1 + (1 + ((6 * L + 3) + 1)) = 6 * L + 6 := by lib_nat

theorem e_add1 (n w : Nat) : n + 1 + w = n + (w + 1) := by lib_nat

theorem e_ones (s w : Nat) : w + (s + 1) = w + 1 + s := by lib_nat

/-- The inner loop: W moved to W2, one added to p per bit. -/
theorem adv_in (xs : List (List Bool)) (q : List IIns) (o j W W2 p t : Nat) (he : AdvAt q o j W W2 p t)
    (hpt : Nat.beq p t = false) (hW2W : Nat.beq W2 W = false) (hpW : Nat.beq p W = false) (htW : Nat.beq t W = false)
    (hjW : Nat.beq j W = false) (hpW2 : Nat.beq p W2 = false) (htW2 : Nat.beq t W2 = false)
    (hjW2 : Nat.beq j W2 = false) (hWp : Nat.beq W p = false) (hWt : Nat.beq W t = false)
    (hW2p : Nat.beq W2 p = false) (hW2t : Nat.beq W2 t = false) (hWW2 : Nat.beq W W2 = false)
    (hjp : Nat.beq j p = false) (hjt : Nat.beq j t = false) (B : Nat) :
    forall (w s : Nat) (x : Nat -> List Bool) (l : List Bool), x W = onesL w -> x W2 = onesL s -> x p = l -> x t = [] ->
      l.length + w <= B ->
      Exists fun N => Exists fun y => N <= w * (6 * B + 6) + 1 /\ IRuns xs q N (o + 1) x (o + 11) y /\
        y W = [] /\ y W2 = onesL (w + s) /\ binV (y p) = binV l + w /\ (y p).length <= l.length + w /\
        y t = [] /\ Keep5 j W W2 p t x y /\ y j = x j
  | 0, s, x, l, hW, hW2, hp, ht, _ =>
    ⟨1, x, Nat.le_of_eq (by rw [Nat.zero_mul]), irun1_pop_nil xs q (o + 1) W (o + 11) (o + 2) (o + 2) he.i1 x hW, hW,
      by rw [hW2, Nat.zero_add], by rw [hp]; rfl, by rw [hp]; exact Nat.le_refl _, ht, fun _ _ _ _ _ _ => rfl, rfl⟩
  | w + 1, s, x, l, hW, hW2, hp, ht, hB => by
    have s1 := irun1_pop_cons xs q (o + 1) W (o + 11) (o + 2) (o + 2) he.i1 x true (onesL w) hW
    let x1 := upd x W (onesL w)
    have s2 := irun1_push xs q (o + 2) W2 true he.i2 x1
    let x2 := upd x1 W2 (true :: x1 W2)
    have h2p : x2 p = l := by
      show upd x1 W2 _ p = l; rw [upd_other x1 W2 p _ hpW2]; show upd x W _ p = l; rw [upd_other x W p _ hpW]; exact hp
    have h2t : x2 t = [] := by
      show upd x1 W2 _ t = []; rw [upd_other x1 W2 t _ htW2]; show upd x W _ t = []; rw [upd_other x W t _ htW]; exact ht
    obtain ⟨N3, x3, h3, R3, p3, t3, k3⟩ := iinc_run xs q (o + 3) p t he.inc hpt l x2 h2p h2t
    rw [e3] at R3
    have s4 := irun1_jmp xs q (o + 10) (o + 1) he.i10 x3
    have h3W : x3 W = onesL w := by
      rw [k3 W hWp hWt]; show upd x1 W2 _ W = _; rw [upd_other x1 W2 W _ hWW2]
      exact upd_same x W _
    have h3W2 : x3 W2 = onesL (s + 1) := by
      rw [k3 W2 hW2p hW2t]; show upd x1 W2 _ W2 = _; rw [upd_same]
      show true :: upd x W (onesL w) W2 = onesL (s + 1)
      rw [upd_other x W W2 _ hW2W, hW2]; rfl
    have hB' : (incL l).length + w <= B :=
      Nat.le_trans (Nat.add_le_add_right (len_incL l) w) (by rw [e_add1]; exact hB)
    obtain ⟨N5, y, h5, R5, yW, yW2, yp, yl, yt, yk, yj⟩ :=
      adv_in xs q o j W W2 p t he hpt hW2W hpW htW hjW hpW2 htW2 hjW2 hWp hWt hW2p hW2t hWW2 hjp hjt B w (s + 1) x3 (incL l) h3W h3W2 p3 t3 hB'
    refine ⟨1 + (1 + (N3 + 1)) + N5, y, ?_, ?_, yW, ?_, ?_, ?_, yt, ?_, ?_⟩
    · have hl : 6 * lead l + 3 <= 6 * B + 3 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans (lead_le l) (Nat.le_trans (Nat.le_add_right _ _) hB))) 3
      have k : 1 + (1 + (N3 + 1)) <= 6 * B + 6 := by
        rw [<- e_inL B]
        exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_trans h3 hl) 1) 1) 1
      exact e_in w B _ N5 k h5
    · exact iruns_seq xs q _ N5 _ _ _ _ _ _
        (iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2 (iruns_seq xs q N3 1 _ _ _ _ _ _ R3 s4))) R5
    · rw [yW2, e_ones]
    · rw [yp, binV_inc, e_add1]
    · exact Nat.le_trans yl (Nat.le_trans (Nat.add_le_add_right (len_incL l) w) (Nat.le_of_eq (e_add1 _ w)))
    · intro i a b c d e
      rw [yk i a b c d e, k3 i d e]
      show upd x1 W2 _ i = x i
      rw [upd_other x1 W2 i _ c]
      exact upd_other x W i _ b
    · rw [yj, k3 j hjp hjt]
      show upd x1 W2 _ j = x j
      rw [upd_other x1 W2 j _ hjW2]
      exact upd_other x W j _ hjW

theorem e_mv (s : Nat) : 1 + (1 + (1 + (s * 3 + 1))) = (s + 1) * 3 + 1 := by lib_nat

theorem e_u (s u : Nat) : s + (u + 1) = s + 1 + u := by lib_nat

/-- The restore loop: W2 moved back onto W. -/
theorem adv_mv (xs : List (List Bool)) (q : List IIns) (o j W W2 p t : Nat) (he : AdvAt q o j W W2 p t)
    (hWW2 : Nat.beq W W2 = false) (hW2W : Nat.beq W2 W = false) :
    forall (s u : Nat) (x : Nat -> List Bool), x W2 = onesL s -> x W = onesL u ->
      Exists fun N => Exists fun y => N <= s * 3 + 1 /\ IRuns xs q N (o + 11) x (o + 14) y /\
        y W2 = [] /\ y W = onesL (s + u) /\ (forall i, Nat.beq i W = false -> Nat.beq i W2 = false -> y i = x i)
  | 0, u, x, h2, h1 =>
    ⟨1, x, Nat.le_of_eq (by rw [Nat.zero_mul]), irun1_pop_nil xs q (o + 11) W2 (o + 14) (o + 12) (o + 12) he.i11 x h2,
      h2, by rw [h1, Nat.zero_add], fun _ _ _ => rfl⟩
  | s + 1, u, x, h2, h1 => by
    have s1 := irun1_pop_cons xs q (o + 11) W2 (o + 14) (o + 12) (o + 12) he.i11 x true (onesL s) h2
    let x1 := upd x W2 (onesL s)
    have s2 := irun1_push xs q (o + 12) W true he.i12 x1
    let x2 := upd x1 W (true :: x1 W)
    have s3 := irun1_jmp xs q (o + 13) (o + 11) he.i13 x2
    have a2 : x2 W2 = onesL s := by
      show upd x1 W _ W2 = _; rw [upd_other x1 W W2 _ hW2W]; exact upd_same x W2 _
    have a1 : x2 W = onesL (u + 1) := by
      show upd x1 W _ W = _; rw [upd_same]
      show true :: upd x W2 (onesL s) W = _
      rw [upd_other x W2 W _ hWW2, h1]; rfl
    obtain ⟨N, y, hN, R, y2, y1, yk⟩ := adv_mv xs q o j W W2 p t he hWW2 hW2W s (u + 1) x2 a2 a1
    refine ⟨1 + (1 + (1 + N)), y, ?_, ?_, y2, by rw [y1, e_u], fun i a b => ?_⟩
    · rw [<- e_mv s]
      exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hN 1) 1) 1
    · exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2 (iruns_seq xs q 1 N _ _ _ _ _ _ s3 R))
    · rw [yk i a b]
      show upd x1 W _ i = x i
      rw [upd_other x1 W i _ a]
      exact upd_other x W2 i _ b

theorem e_out (J w B N1 N2 N3 : Nat) (h1 : N1 <= w * (6 * B + 6) + 1) (h2 : N2 <= w * 3 + 1)
    (h3 : N3 <= J * (w * (6 * B + 6) + w * 3 + 4) + 1) :
    1 + (N1 + (N2 + (1 + N3))) <= (J + 1) * (w * (6 * B + 6) + w * 3 + 4) + 1 := by
  have e : (J + 1) * (w * (6 * B + 6) + w * 3 + 4) + 1 =
      1 + ((w * (6 * B + 6) + 1) + ((w * 3 + 1) + (1 + (J * (w * (6 * B + 6) + w * 3 + 4) + 1)))) := by lib_nat
  rw [e]
  exact Nat.add_le_add_left (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add_left h3 1))) 1

theorem e_Jw (L J w : Nat) : L + (J + 1) * w = L + w + J * w := by lib_nat

theorem e_bv (v w J : Nat) : v + w + J * w = v + (J + 1) * w := by lib_nat

/-- The whole gadget: the binary position in p grows by J w. -/
theorem adv_run (xs : List (List Bool)) (q : List IIns) (o j W W2 p t : Nat) (he : AdvAt q o j W W2 p t)
    (hpt : Nat.beq p t = false) (hW2W : Nat.beq W2 W = false) (hpW : Nat.beq p W = false) (htW : Nat.beq t W = false)
    (hjW : Nat.beq j W = false) (hpW2 : Nat.beq p W2 = false) (htW2 : Nat.beq t W2 = false)
    (hjW2 : Nat.beq j W2 = false) (hWp : Nat.beq W p = false) (hWt : Nat.beq W t = false)
    (hW2p : Nat.beq W2 p = false) (hW2t : Nat.beq W2 t = false) (hWW2 : Nat.beq W W2 = false)
    (hjp : Nat.beq j p = false) (hjt : Nat.beq j t = false) (hWj : Nat.beq W j = false) (hW2j : Nat.beq W2 j = false)
    (hpj : Nat.beq p j = false) (htj : Nat.beq t j = false) (w B : Nat) :
    forall (J : Nat) (x : Nat -> List Bool) (l : List Bool), x j = onesL J -> x W = onesL w -> x W2 = [] -> x p = l ->
      x t = [] -> l.length + J * w <= B ->
      Exists fun N => Exists fun y => N <= J * (w * (6 * B + 6) + w * 3 + 4) + 1 /\ IRuns xs q N o x (o + 15) y /\
        y j = [] /\ y W = onesL w /\ y W2 = [] /\ binV (y p) = binV l + J * w /\ (y p).length <= l.length + J * w /\
        y t = [] /\ Keep5 j W W2 p t x y
  | 0, x, l, hj, hW, hW2, hp, ht, _ =>
    ⟨1, x, Nat.le_of_eq (by rw [Nat.zero_mul]), irun1_pop_nil xs q o j (o + 15) (o + 1) (o + 1) he.i0 x hj, hj, hW, hW2,
      by rw [hp, Nat.zero_mul]; rfl, by rw [hp, Nat.zero_mul]; exact Nat.le_refl _, ht, fun _ _ _ _ _ _ => rfl⟩
  | J + 1, x, l, hj, hW, hW2, hp, ht, hB => by
    have s0 := irun1_pop_cons xs q o j (o + 15) (o + 1) (o + 1) he.i0 x true (onesL J) hj
    let x0 := upd x j (onesL J)
    have a0W : x0 W = onesL w := by show upd x j _ W = _; rw [upd_other x j W _ hWj]; exact hW
    have a0W2 : x0 W2 = onesL 0 := by show upd x j _ W2 = _; rw [upd_other x j W2 _ hW2j]; exact hW2
    have a0p : x0 p = l := by show upd x j _ p = _; rw [upd_other x j p _ hpj]; exact hp
    have a0t : x0 t = [] := by show upd x j _ t = _; rw [upd_other x j t _ htj]; exact ht
    have hB1 : l.length + w <= B := Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.one_mul w).symm)
      (Nat.mul_le_mul_right w (Nat.succ_le_succ (Nat.zero_le J)))) _) hB
    obtain ⟨N1, y1, h1, R1, y1W, y1W2, y1p, y1l, y1t, y1k, y1j⟩ :=
      adv_in xs q o j W W2 p t he hpt hW2W hpW htW hjW hpW2 htW2 hjW2 hWp hWt hW2p hW2t hWW2 hjp hjt B w 0 x0 l a0W a0W2 a0p a0t hB1
    obtain ⟨N2, y2, h2, R2, y2W2, y2W, y2k⟩ := adv_mv xs q o j W W2 p t he hWW2 hW2W w 0 y1 y1W2 y1W
    have s3 := irun1_jmp xs q (o + 14) o he.i14 y2
    have b2p : binV (y2 p) = binV l + w := by rw [y2k p hpW hpW2]; exact y1p
    have l2p : (y2 p).length <= l.length + w := by rw [y2k p hpW hpW2]; exact y1l
    have hB2 : (y2 p).length + J * w <= B :=
      Nat.le_trans (Nat.add_le_add_right l2p _) (Nat.le_trans (Nat.le_of_eq (e_Jw l.length J w).symm) hB)
    obtain ⟨N4, y, h4, R4, yj, yW, yW2, yp, yl, yt, yk⟩ :=
      adv_run xs q o j W W2 p t he hpt hW2W hpW htW hjW hpW2 htW2 hjW2 hWp hWt hW2p hW2t hWW2 hjp hjt hWj hW2j hpj htj w B J y2 (y2 p)
        (by rw [y2k j hjW hjW2, y1j]; exact upd_same x j _) y2W y2W2 rfl (by rw [y2k t htW htW2]; exact y1t) hB2
    refine ⟨1 + (N1 + (N2 + (1 + N4))), y, e_out J w B N1 N2 N4 h1 h2 h4,
      iruns_seq xs q 1 _ _ _ _ _ _ _ s0 (iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 _ _ _ _ _ _ _ R2
        (iruns_seq xs q 1 N4 _ _ _ _ _ _ s3 R4))), yj, yW, yW2, ?_, ?_, yt, fun i a b c d e => ?_⟩
    · rw [yp, b2p, e_bv]
    · exact Nat.le_trans yl (Nat.le_trans (Nat.add_le_add_right l2p _) (Nat.le_of_eq (by rw [e_Jw])))
    · rw [yk i a b c d e, y2k i b c, y1k i a b c d e]
      exact upd_other x j i _ a

end Found.Pnp1290

#print axioms Found.Pnp1290.e3
#print axioms Found.Pnp1290.e_in
#print axioms Found.Pnp1290.e_inL
#print axioms Found.Pnp1290.e_add1
#print axioms Found.Pnp1290.e_ones
#print axioms Found.Pnp1290.adv_in
#print axioms Found.Pnp1290.e_mv
#print axioms Found.Pnp1290.e_u
#print axioms Found.Pnp1290.adv_mv
#print axioms Found.Pnp1290.e_out
#print axioms Found.Pnp1290.e_Jw
#print axioms Found.Pnp1290.e_bv
#print axioms Found.Pnp1290.adv_run

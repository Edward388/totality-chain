/-
  T330 piece 1147. found/Pnp1147 -- the program walk of the range check with a potential bound
  (route (a)-2, PNP_MAP note 91 (d): Pnp1045 bounds every INC of the record position i and the code
  position j by 9 + 6 J with pow2 J above both positions, so a walk over p1 costs |p1| 18 J more than
  its length; here the runs are bounded with the potential 6 ones (i) + 6 ones (j), as in Pnp819
  iinc_chainA and Pnp846 iskip_run: one round over an instruction costs costF (flds ins) + 52 plus
  the drop of the potential, the walk over p1 costs costP p1 + 11 |p1| + 2 plus the drop, and a walk
  that reaches Bad costs at most costP P + 11 |P| + 12 plus the starting potential; no bound J).

  rndP, pot1, wC, wE, tw, oE: the arithmetic. wroundP, walk_inP, walk_outP.
    * rndP, pot1, wC, wE, tw, oE, wroundP, walk_inP, walk_outP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1045
import found.Pnp1142

namespace Found.Pnp1147

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp822 (encI encP)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp801 (irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)
open Found.Pnp804 (IIncChain)
open Found.Pnp819 (iinc_chainA)
open Found.Pnp831 (beq_symm)
open Found.Pnp843 (unAs lenF)
open Found.Pnp844 (hdrB flds)
open Found.Pnp846 (ISkipAt iskip_run)
open Found.Pnp847 (encP_cons)
open Found.Pnp963 (rd_open rd_end)
open Found.Pnp763 (len_app')

open Found.Pnp9 (pow2)
open Found.Pnp819 (ones)
open Found.Pnp843 (costF)
open Found.Pnp847 (costP)
open Found.Pnp964 (WalkAt)

open Found.Pnp1045 (pre_lt)
open Found.Pnp1142 (pot2)

theorem rndP (N1 N2 N3 F a0 a1 b0 b1 b2 : Nat) (c1 : N1 + a1 <= 9 * 1 + a0) (c2 : N2 + b1 <= 9 * 1 + b0)
    (c3 : N3 + b2 <= F + 30 + b1) : 1 + 1 + N1 + 1 + N2 + N3 + 1 + (a1 + b2) <= F + 52 + (a0 + b0) := by
  have p := pot2 N2 N3 (9 * 1) (F + 30) b0 b1 b2 c2 c3
  have q := Nat.add_le_add c1 p
  have e1 : 1 + 1 + N1 + 1 + N2 + N3 + 1 + (a1 + b2) = 4 + (N1 + a1 + (N2 + N3 + b2)) := by lib_nat
  have e2 : 4 + (9 * 1 + a0 + (9 * 1 + (F + 30) + b0)) = F + 52 + (a0 + b0) := by lib_nat
  rw [e1, ← e2]; exact Nat.add_le_add_left q 4

theorem pot1 (a b A B p0 p1 : Nat) (h1 : a + p1 <= A + p0) (h2 : b <= B + p1) : a + b <= A + B + p0 := by
  have e1 : a + (B + p1) = (a + p1) + B := by lib_nat
  have e2 : A + p0 + B = A + B + p0 := by lib_nat
  exact Nat.le_trans (Nat.add_le_add_left h2 a) (by rw [e1, ← e2]; exact Nat.add_le_add_right h1 B)

theorem wC (F C l X : Nat) : F + 52 + (C + l * 11 + 2) + X = F + 41 + C + (l + 1) * 11 + 2 + X := by lib_nat

theorem wE (X : Nat) : 1 + 1 + X <= costP [] + ([] : List IIns).length * 11 + 2 + X :=
  Nat.le_of_eq (by show 1 + 1 + X = 0 + 0 * 11 + 2 + X; lib_nat)

theorem tw (C X : Nat) : 1 + 1 <= C + 12 + X :=
  Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_trans (Nat.le_add_left 12 C) (Nat.le_add_right _ X))

theorem oE (n X : Nat) (h : n <= 12 + X) : n <= costP [] + ([] : List IIns).length * 11 + 12 + X :=
  Nat.le_trans h (Nat.le_of_eq (by show 12 + X = 0 + 0 * 11 + 12 + X; lib_nat))

section
variable (xs : List (List Bool)) (q : List IIns) (o k i k2 j c t W E X A B Pp Pq Pj Pr Ok Bad : Nat)
  (h : WalkAt q o k i k2 j c t W E X A B Pp Pq Pj Pr Ok Bad)
  (hjc : Nat.beq j c = false) (htc : Nat.beq t c = false) (hjt : Nat.beq j t = false)
  (hij : Nat.beq i j = false) (hic : Nat.beq i c = false) (hit : Nat.beq i t = false)
  (hWi : Nat.beq W i = false) (hWj : Nat.beq W j = false) (hWc : Nat.beq W c = false) (hWt : Nat.beq W t = false)

include h hjc htc hjt hij hic hit hWi hWj hWc hWt in
theorem wroundP (ins : IIns) (p : List IIns) (s pre : List Bool) (pos m : Nat) (x : Nat -> List Bool)
    (hk2 : nthS xs k2 = some (pre ++ encP (ins :: p) s)) (hy : binV (x j) = pre.length) (ht : x t = [])
    (hx : binV (x i) = pos) (hb : strAt xs k pos = some true) (hW : x W = trs (m + 1)) :
    Exists fun N => Exists fun y => N + (6 * ones (y i) + 6 * ones (y j)) <= costF (flds ins) + 52 + (6 * ones (x i) + 6 * ones (x j)) /\ IRuns xs q N o x o y /\
      binV (y j) = (pre ++ (true :: (hdrB ins ++ unAs (flds ins) []))).length /\ y t = [] /\ binV (y i) = pos + 1 /\
      y W = trs m /\ forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false ->
        Nat.beq r t = false -> Nat.beq r W = false -> y r = x r := by
  have r0 := irun1_rdx xs q o k i Bad E (o + 1) h.rr x
  rw [hx, hb] at r0
  have r0' := irun1_pop_cons xs q (o + 1) W Bad (o + 2) (o + 2) h.pw x true (trs m) hW
  let x1 := upd x W (trs m)
  have kx : forall r, Nat.beq r W = false -> x1 r = x r := fun r hr => upd_other x W r _ hr
  have x1i : x1 i = x i := kx i (beq_symm W i hWi)
  have x1t : x1 t = [] := (kx t (beq_symm W t hWt)).trans ht
  obtain ⟨N1, y1, c1, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 (o + 2) (x1 i) x1 h.ii rfl x1t
  have y1j : y1 j = x j := (k1 j (beq_symm i j hij) hjt).trans (kx j (beq_symm W j hWj))
  have r1 := rd_open xs q (o + 9) k2 j Bad Bad (o + 10) h.rp pre s ins p hk2 y1 (by rw [y1j]; exact hy)
  obtain ⟨N2, y2, c2, R2, j2, t2, k2'⟩ := iinc_chainA xs q j t hjt 1 (o + 10) (y1 j) y1 h.ij rfl t1
  have y2i : y2 i = y1 i := k2' i hij hit
  have sp := encP_cons pre s ins p
  have hk1 : nthS xs k2 = some ((pre ++ [true]) ++ encI ins (encP p s)) := by rw [← sp.1]; exact hk2
  have y2j : binV (y2 j) = (pre ++ [true]).length := by rw [j2, y1j, hy, len_app']; rfl
  obtain ⟨N3, y3, c3, R3, j3, t3, k3⟩ := iskip_run xs q (o + 17) k2 j c t X A B Pp Pq Pj Pr h.sk hjc htc hjt ins
    (encP p s) (pre ++ [true]) hk1 y2 y2j t2
  have R4 := irun1_jmp xs q X o h.jb y3
  have fr : forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false ->
      Nat.beq r t = false -> y3 r = x1 r := fun r ri rj rc rt => by
    rw [k3 r rj rc rt, k2' r rj rt, k1 r ri rt]
  have ei : y3 i = y1 i := by rw [k3 i hij hic hit, y2i]
  rw [x1i] at c1
  rw [y1j] at c2
  refine ⟨1 + 1 + N1 + 1 + N2 + N3 + 1, y3, by rw [ei]; exact rndP N1 N2 N3 _ _ _ _ _ _ c1 c2 c3, ?_, ?_, t3, ?_, ?_,
    fun r ri rj rc rt rW => (fr r ri rj rc rt).trans (kx r rW)⟩
  · exact iruns_seq xs q _ 1 o X o x y3 y3 (iruns_seq xs q _ N3 o (o + 17) X x y2 y3
      (iruns_seq xs q _ N2 o (o + 10) (o + 17) x y1 y2 (iruns_seq xs q _ 1 o (o + 9) (o + 10) x y1 y1
        (iruns_seq xs q _ N1 o (o + 2) (o + 9) x x1 y1 (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x x1 r0 r0') R1) r1) R2) R3) R4
  · rw [j3, sp.2.2, len_app']
    show pre.length + 1 + (hdrB ins).length + lenF (flds ins) = pre.length + (1 + (hdrB ins).length + lenF (flds ins))
    rw [Nat.add_assoc pre.length 1, Nat.add_assoc pre.length]
  · rw [k3 i hij hic hit, y2i, i1, x1i, hx]
  · rw [fr W hWi hWj hWc hWt]; exact upd_same x W _

include h hjc htc hjt hij hic hit hWi hWj hWc hWt in
theorem walk_inP (s : List Bool) (p2 : List IIns) (ins : IIns) (m : Nat) :
    forall (p1 : List IIns) (pre : List Bool) (pos : Nat) (x : Nat -> List Bool),
      nthS xs k2 = some (pre ++ encP (p1 ++ ins :: p2) s) -> binV (x j) = pre.length -> x t = [] ->
      binV (x i) = pos -> x W = trs (p1.length + m) -> (forall e, e < p1.length -> strAt xs k (pos + e) = some true) ->
      strAt xs k (pos + p1.length) = some false ->
      Exists fun N => Exists fun y => N + (6 * ones (y i) + 6 * ones (y j)) <= costP p1 + p1.length * 11 + 2 + (6 * ones (x i) + 6 * ones (x j)) /\ IRuns xs q N o x Ok y /\
        binV (y i) = pos + p1.length /\ y W = trs m /\ y t = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r j = false -> Nat.beq r c = false ->
          Nat.beq r t = false -> Nat.beq r W = false -> y r = x r
  | [], pre, pos, x, hk, hy, ht, hx, hW, _, hf => by
    have r0 := irun1_rdx xs q o k i Bad E (o + 1) h.rr x
    have hf0 : strAt xs k (pos + 0) = some false := hf
    rw [hx, show pos = pos + 0 from rfl, hf0] at r0
    have r1 := rd_open xs q E k2 j Bad Bad Ok h.fe pre s ins p2 hk x hy
    refine ⟨1 + 1, x, wE _, iruns_seq xs q 1 1 o E Ok x x x r0 r1, hx, ?_,
      ht, fun _ _ _ _ _ _ => rfl⟩
    rw [hW]; exact congrArg trs (Nat.zero_add m)
  | a :: p1, pre, pos, x, hk, hy, ht, hx, hW, ho, hf => by
    have hb : strAt xs k pos = some true := by
      have := ho 0 (Nat.zero_lt_succ _); rw [Nat.add_zero] at this; exact this
    have hW' : x W = trs ((p1.length + m) + 1) := by
      rw [hW]; exact congrArg trs (by show p1.length + 1 + m = _; lib_nat)
    obtain ⟨N1, y1, b1, R1, j1, t1, i1, w1, f1⟩ := wroundP xs q o k i k2 j c t W E X A B Pp Pq Pj Pr Ok Bad h hjc htc
      hjt hij hic hit hWi hWj hWc hWt a (p1 ++ ins :: p2) s pre pos (p1.length + m) x hk hy ht hx hb hW'
    have hk2 := (encP_cons pre s a (p1 ++ ins :: p2)).2.1
    obtain ⟨N2, y2, b2, R2, i2, w2, t2, f2⟩ := walk_inP s p2 ins m p1 _ (pos + 1) y1 (by rw [← hk2]; exact hk) j1 t1 i1 w1
      (fun e he => by
        have := ho (e + 1) (Nat.succ_lt_succ he)
        rw [show pos + 1 + e = pos + (e + 1) by rw [Nat.add_assoc, Nat.add_comm 1 e]]; exact this)
      (by rw [show pos + 1 + p1.length = pos + (p1.length + 1) by rw [Nat.add_assoc, Nat.add_comm 1]]; exact hf)
    refine ⟨N1 + N2, y2, ?_, iruns_seq xs q N1 N2 o o Ok x y1 y2 R1 R2,
      ?_, w2, t2, fun r ri rj rc rt rW => (f2 r ri rj rc rt rW).trans (f1 r ri rj rc rt rW)⟩
    · have p := pot2 N1 N2 _ _ _ _ _ b1 b2
      show N1 + N2 + _ <= costF (flds a) + 41 + costP p1 + (p1.length + 1) * 11 + 2 + _
      rw [← wC]; exact p
    · rw [i2]; show pos + 1 + p1.length = pos + (p1.length + 1)
      rw [Nat.add_assoc, Nat.add_comm 1]

include h hjc htc hjt hij hic hit hWi hWj hWc hWt in
theorem walk_outP (s : List Bool) :
    forall (P : List IIns) (pre : List Bool) (pos m : Nat) (x : Nat -> List Bool),
      nthS xs k2 = some (pre ++ encP P s) -> binV (x j) = pre.length -> x t = [] ->
      binV (x i) = pos -> x W = trs m -> (forall e, e < P.length -> strAt xs k (pos + e) = some true) ->
      Exists fun N => Exists fun y => N <= costP P + P.length * 11 + 12 + (6 * ones (x i) + 6 * ones (x j)) /\ IRuns xs q N o x Bad y
  | [], pre, pos, m, x, hk, hy, ht, hx, hW, _ => by
    have r0 := irun1_rdx xs q o k i Bad E (o + 1) h.rr x
    rw [hx] at r0
    have two : 2 <= 12 + (6 * ones (x i) + 6 * ones (x j)) := Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right 12 _)
    cases eb : strAt xs k pos with
    | none => rw [eb] at r0; exact ⟨1, x, oE _ _ (Nat.le_trans (Nat.le_succ 1) two), r0⟩
    | some b =>
      cases b with
      | false =>
        rw [eb] at r0
        have r1 := rd_end xs q E k2 j Bad Bad Ok h.fe pre s hk x hy
        exact ⟨1 + 1, x, oE _ _ two, iruns_seq xs q 1 1 o E Bad x x x r0 r1⟩
      | true =>
        rw [eb] at r0
        cases m with
        | zero =>
          have r1 := irun1_pop_nil xs q (o + 1) W Bad (o + 2) (o + 2) h.pw x hW
          exact ⟨1 + 1, x, oE _ _ two, iruns_seq xs q 1 1 o (o + 1) Bad x x x r0 r1⟩
        | succ m =>
          have r1 := irun1_pop_cons xs q (o + 1) W Bad (o + 2) (o + 2) h.pw x true (trs m) hW
          let x1 := upd x W (trs m)
          have kx : forall r, Nat.beq r W = false -> x1 r = x r := fun r hr => upd_other x W r _ hr
          have x1t : x1 t = [] := (kx t (beq_symm W t hWt)).trans ht
          obtain ⟨N1, y1, c1, R1, _, _, k1⟩ := iinc_chainA xs q i t hit 1 (o + 2) (x1 i) x1 h.ii rfl x1t
          rw [kx i (beq_symm W i hWi)] at c1
          have b1 : N1 <= 9 + (6 * ones (x i) + 6 * ones (x j)) := Nat.le_trans (Found.Pnp1045.nle _ _ _ c1)
            (Nat.add_le_add_left (Nat.le_add_right _ _) _)
          have y1j : y1 j = x j := (k1 j (beq_symm i j hij) hjt).trans (kx j (beq_symm W j hWj))
          have r2 := rd_end xs q (o + 9) k2 j Bad Bad (o + 10) h.rp pre s hk y1 (by rw [y1j]; exact hy)
          refine ⟨1 + 1 + N1 + 1, y1, oE _ _ ?_, iruns_seq xs q _ 1 o (o + 9) Bad x y1 y1
            (iruns_seq xs q _ N1 o (o + 2) (o + 9) x x1 y1 (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x x1 r0 r1) R1) r2⟩
          refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left b1 (1 + 1)) 1) (Nat.le_of_eq (by lib_nat))
  | a :: P, pre, pos, m, x, hk, hy, ht, hx, hW, ho => by
    have hb : strAt xs k pos = some true := by
      have := ho 0 (Nat.zero_lt_succ _); rw [Nat.add_zero] at this; exact this
    cases m with
    | zero =>
      have r0 := irun1_rdx xs q o k i Bad E (o + 1) h.rr x
      rw [hx, hb] at r0
      have r1 := irun1_pop_nil xs q (o + 1) W Bad (o + 2) (o + 2) h.pw x hW
      exact ⟨1 + 1, x, tw _ _,
        iruns_seq xs q 1 1 o (o + 1) Bad x x x r0 r1⟩
    | succ m =>
      obtain ⟨N1, y1, b1, R1, j1, t1, i1, w1, _⟩ := wroundP xs q o k i k2 j c t W E X A B Pp Pq Pj Pr Ok Bad h hjc htc
        hjt hij hic hit hWi hWj hWc hWt a P s pre pos m x hk hy ht hx hb hW
      have hk2 := (encP_cons pre s a P).2.1
      obtain ⟨N2, y2, b2, R2⟩ := walk_outP s P _ (pos + 1) m y1 (by rw [← hk2]; exact hk) j1 t1 i1 w1
        (fun e he => by
          have := ho (e + 1) (Nat.succ_lt_succ he)
          rw [show pos + 1 + e = pos + (e + 1) by rw [Nat.add_assoc, Nat.add_comm 1 e]]; exact this)
      refine ⟨N1 + N2, y2, ?_, iruns_seq xs q N1 N2 o o Bad x y1 y2 R1 R2⟩
      have p := pot1 N1 N2 _ _ _ _ b1 b2
      show N1 + N2 <= costF (flds a) + 41 + costP P + (P.length + 1) * 11 + 12 + _
      exact Nat.le_trans p (Nat.le_of_eq (by lib_nat))

end

end Found.Pnp1147

#print axioms Found.Pnp1147.rndP
#print axioms Found.Pnp1147.pot1
#print axioms Found.Pnp1147.wC
#print axioms Found.Pnp1147.wE
#print axioms Found.Pnp1147.tw
#print axioms Found.Pnp1147.oE
#print axioms Found.Pnp1147.wroundP
#print axioms Found.Pnp1147.walk_inP
#print axioms Found.Pnp1147.walk_outP

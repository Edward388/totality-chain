/-
  T330 piece 1310. found/Pnp1310 -- one step of the indexed machine is one block of the normalizing
  translation on the short-read machine (route (a)-2, step (viii), PNP_MAP note 91 progress 43: a
  configuration c of P (indexed machine) and a configuration d of Q correspond (NCorr) when d.pc is
  the address of block c.pc, the registers below T agree and register r + T holds the normal form of
  register r. If Q holds the blocks of nP (Pnp1308), the instructions of P use registers below T
  (NOk) and every string has at most 2^m bits, then the short-read machine runs the block of the
  current instruction in Q in at most 5 steps to a configuration corresponding to istep of c (nstep):
  the read through the normal form gives the same answer as the indexed read (Pnp1307)).

  NCorr, NOk; nrm_true, nrm_false_nil, nrm_false_cons, nrm_tl, nb_lt, nb_gt, lt_nr, out_nrm, nstep.
    * NCorr, NOk; nrm_tl, out_nrm, nstep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1308
import found.Pnp1309
import found.Pnp1305

namespace Found.Pnp1310

open Found.Pnp20 (Ins Cfg upd upd_same upd_other exec popTo)
open Found.Pnp774 (IIns inthI binV strAt iexec istep)
open Found.Pnp799 (bsel3)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (outW out_eq dp_long)
open Found.Pnp1304 (PlacedAt mnL mn_lt)
open Found.Pnp1305 (nb_lt nb_gt beq_addR)
open Found.Pnp1307 (nrm binV_nrm read_nrm)
open Found.Pnp1308 (Nr nadr nBody len_nBody)
open Found.Pnp1309 (IRW irw_seq irw_push irw_jmp irw_pop_nil irw_pop_cons irw_rdx)

structure NCorr (T L : Nat) (c d : Cfg) : Prop where
  pc : d.pc = nadr L c.pc
  lo : forall r, r < T -> d.regs r = c.regs r
  nf : forall r, r < T -> d.regs (Nr T r) = nrm (c.regs r)

def NOk (T : Nat) : IIns -> Prop
  | .base (.push r _) => r < T
  | .base (.pop r _ _ _) => r < T
  | .base (.jmp _) => True
  | .rdx _ i _ _ _ => i < T

theorem nrm_true (l : List Bool) : nrm (true :: l) = true :: nrm l := rfl

theorem nrm_false_nil (l : List Bool) (h : nrm l = []) : nrm (false :: l) = [] := by
  show (match false, nrm l with
    | true, n => true :: n
    | false, [] => []
    | false, x :: n => false :: x :: n) = []
  rw [h]

theorem nrm_false_cons (l : List Bool) (x : Bool) (n : List Bool) (h : nrm l = x :: n) :
    nrm (false :: l) = false :: x :: n := by
  show (match false, nrm l with
    | true, n => true :: n
    | false, [] => []
    | false, x :: n => false :: x :: n) = _
  rw [h]

/-- A pop of the register is at most one pop of its normal form. -/
theorem nrm_tl (b : Bool) (t : List Bool) :
    (nrm (b :: t) = [] /\ nrm t = []) \/ Exists fun y => nrm (b :: t) = y :: nrm t := by
  cases b with
  | true => exact Or.inr ⟨true, rfl⟩
  | false =>
    cases e : nrm t with
    | nil => exact Or.inl ⟨nrm_false_nil t e, rfl⟩
    | cons x n => exact Or.inr ⟨false, nrm_false_cons t x n e⟩

theorem lt_nr (T r r' : Nat) (h : r' < T) : r' < Nr T r :=
  Nat.lt_of_lt_of_le h (Nat.le_add_left T r)

theorem nr_ne (T r r' : Nat) (h : Nat.beq r' r = false) : Nat.beq (Nr T r') (Nr T r) = false := by
  show Nat.beq (r' + T) (r + T) = false
  rw [beq_addR]; exact h

/-- The short read through the normal form is the indexed read. -/
theorem out_nrm (m : Nat) (xs : List (List Bool)) (hx : forall x, x ∈ xs -> x.length <= pw 2 m)
    (x : Nat -> List Bool) (k j : Nat) (l : List Bool) (h : x j = nrm l) :
    outW m xs x k j = strAt xs k (binV l) := by
  cases read_nrm m xs hx k l with
  | inl q =>
    have q' : (x j).length <= m := by rw [h]; exact q
    rw [<- out_eq m xs x k j q', h, binV_nrm]
  | inr q =>
    rw [binV_nrm] at q
    rw [q]
    cases Nat.lt_or_ge m (x j).length with
    | inl hl =>
      obtain ⟨a1, t1, e1⟩ := dp_long m (x j) hl
      show (match Found.Pnp1234.dp m (x j) with
        | [] => strAt xs k (binV (x j))
        | _ :: _ => none) = none
      rw [e1]
    | inr hl =>
      rw [<- out_eq m xs x k j hl, h, binV_nrm]; exact q

theorem le5 (n : Nat) (h : n <= 5) : n <= 5 := h

/-- One step of P is one block of Q on the short-read machine. -/
theorem nstep (m : Nat) (xs : List (List Bool)) (hx : forall x, x ∈ xs -> x.length <= pw 2 m)
    (Q : List IIns) (T L : Nat) (P : List IIns)
    (hQ : forall n ins, inthI P n = some ins -> PlacedAt Q (9 * n) (nBody T L n ins))
    (c d : Cfg) (ins : IIns) (hins : inthI P c.pc = some ins) (hlt : c.pc < L) (hok : NOk T ins)
    (hc : NCorr T L c d) :
    Exists fun N => Exists fun d' : Cfg => N <= 5 /\ IRW m xs Q N d.pc d.regs d'.pc d'.regs /\
      NCorr T L (istep xs P c) d' := by
  have hp := hQ c.pc ins hins
  have I : forall j, j < 9 -> inthI Q (9 * c.pc + j) = inthI (nBody T L c.pc ins) j :=
    fun j hj => hp j (by rw [len_nBody]; exact hj)
  have hd : d.pc = 9 * c.pc := by rw [hc.pc]; show 9 * mnL c.pc L = _; rw [mn_lt c.pc L hlt]
  have hs : istep xs P c = iexec xs c (some ins) := by
    show iexec xs c (inthI P c.pc) = _; rw [hins]
  rw [hs, hd]
  have l1 : 1 < 9 := Nat.le_of_ble_eq_true rfl
  have l2 : 2 < 9 := Nat.le_of_ble_eq_true rfl
  have l3 : 3 < 9 := Nat.le_of_ble_eq_true rfl
  have l4 : 4 < 9 := Nat.le_of_ble_eq_true rfl
  have l5 : 5 < 9 := Nat.le_of_ble_eq_true rfl
  have l6 : 6 < 9 := Nat.le_of_ble_eq_true rfl
  have l7 : 7 < 9 := Nat.le_of_ble_eq_true rfl
  have l8 : 8 < 9 := Nat.le_of_ble_eq_true rfl
  let x := d.regs
  -- registers of d other than r and its normal form stay
  have keep : forall (r : Nat) (hr : r < T) (y : Nat -> List Bool) (c' : Cfg) (pc' : Nat),
      pc' = nadr L c'.pc ->
      (forall r', r' < T -> Nat.beq r' r = false -> c'.regs r' = c.regs r') ->
      (forall r', r' < T -> Nat.beq r' r = false -> y r' = x r' /\ y (Nr T r') = x (Nr T r')) ->
      y r = c'.regs r -> y (Nr T r) = nrm (c'.regs r) -> NCorr T L c' (Cfg.mk pc' y) := by
    intro r hr y c' pc' hpc hc' hy yr ynr
    refine ⟨hpc, fun r' hr' => ?_, fun r' hr' => ?_⟩
    · cases e : Nat.beq r' r with
      | true => rw [Found.Pnp1279.eq_of_beq r' r e]; exact yr
      | false => show y r' = _; rw [(hy r' hr' e).1, hc' r' hr' e]; exact hc.lo r' hr'
    · cases e : Nat.beq r' r with
      | true => rw [Found.Pnp1279.eq_of_beq r' r e]; exact ynr
      | false => show y (Nr T r') = _; rw [(hy r' hr' e).2, hc' r' hr' e]; exact hc.nf r' hr'
  cases ins with
  | base ins0 =>
    cases ins0 with
    | push r b =>
      have hr : r < T := hok
      have xr : x r = c.regs r := hc.lo r hr
      have xn : x (Nr T r) = nrm (c.regs r) := hc.nf r hr
      have hc' : forall r', r' < T -> Nat.beq r' r = false -> (upd c.regs r (b :: c.regs r)) r' = c.regs r' :=
        fun r' _ e => upd_other c.regs r r' _ e
      have i0 : inthI Q (9 * c.pc) = some (.base (.push r b)) := by
        cases b <;> exact (I 0 (Nat.zero_lt_succ _)).trans rfl
      have s1 := irw_push m xs Q _ r b i0 x
      let x1 := upd x r (b :: x r)
      have x1o : forall s, Nat.beq s r = false -> x1 s = x s := fun s e => upd_other x r s _ e
      have x1n : x1 (Nr T r) = nrm (c.regs r) := by rw [x1o _ (nb_gt _ r (lt_nr T r r hr))]; exact xn
      have x1r : x1 r = b :: c.regs r := by show upd x r _ r = _; rw [upd_same, xr]
      cases b with
      | true =>
        have i1 : inthI Q (9 * c.pc + 1) = some (.base (.push (Nr T r) true)) := (I 1 l1).trans rfl
        have i2 : inthI Q (9 * c.pc + 2) = some (.base (.jmp (nadr L (c.pc + 1)))) := (I 2 l2).trans rfl
        have s2 := irw_push m xs Q _ (Nr T r) true i1 x1
        let y := upd x1 (Nr T r) (true :: x1 (Nr T r))
        have s3 := irw_jmp m xs Q _ _ i2 y
        refine ⟨1 + (1 + 1), Cfg.mk (nadr L (c.pc + 1)) y, le5 3 (Nat.le_of_ble_eq_true rfl),
          irw_seq m xs Q 1 _ _ _ _ _ _ _ s1 (irw_seq m xs Q 1 1 _ _ _ _ _ _ s2 s3), ?_⟩
        refine keep r hr y _ _ rfl hc' (fun r' hr' e => ⟨?_, ?_⟩) ?_ ?_
        · show upd x1 (Nr T r) _ r' = _
          rw [upd_other x1 (Nr T r) r' _ (nb_lt r' _ (lt_nr T r r' hr'))]; exact x1o r' e
        · show upd x1 (Nr T r) _ (Nr T r') = _
          rw [upd_other x1 (Nr T r) _ _ (nr_ne T r r' e)]; exact x1o _ (nb_gt _ r (lt_nr T r' r hr))
        · show upd x1 (Nr T r) _ r = upd c.regs r (true :: c.regs r) r
          rw [upd_other x1 (Nr T r) r _ (nb_lt r _ (lt_nr T r r hr)), upd_same]; exact x1r
        · show upd x1 (Nr T r) (true :: x1 (Nr T r)) (Nr T r) = nrm (upd c.regs r (true :: c.regs r) r)
          rw [upd_same, upd_same, x1n]; rfl
      | false =>
        have i1 : inthI Q (9 * c.pc + 1) =
            some (.base (.pop (Nr T r) (9 * c.pc + 2) (9 * c.pc + 3) (9 * c.pc + 6))) := (I 1 l1).trans rfl
        have i2 : inthI Q (9 * c.pc + 2) = some (.base (.jmp (nadr L (c.pc + 1)))) := (I 2 l2).trans rfl
        cases e0 : nrm (c.regs r) with
        | nil =>
          have s2 := irw_pop_nil m xs Q _ (Nr T r) _ _ _ i1 x1 (by rw [x1n, e0])
          have s3 := irw_jmp m xs Q _ _ i2 x1
          refine ⟨1 + (1 + 1), Cfg.mk (nadr L (c.pc + 1)) x1, le5 3 (Nat.le_of_ble_eq_true rfl),
            irw_seq m xs Q 1 _ _ _ _ _ _ _ s1 (irw_seq m xs Q 1 1 _ _ _ _ _ _ s2 s3), ?_⟩
          refine keep r hr x1 _ _ rfl hc' (fun r' hr' e => ⟨x1o r' e, x1o _ (nb_gt _ r (lt_nr T r' r hr))⟩) ?_ ?_
          · show x1 r = upd c.regs r (false :: c.regs r) r
            rw [upd_same]; exact x1r
          · show x1 (Nr T r) = nrm (upd c.regs r (false :: c.regs r) r)
            rw [upd_same, x1n, e0, nrm_false_nil (c.regs r) e0]
        | cons y0 n =>
          have s2 := irw_pop_cons m xs Q _ (Nr T r) _ _ _ i1 x1 y0 n (by rw [x1n, e0])
          let x2 := upd x1 (Nr T r) n
          have fin : forall (k0 : Nat), k0 + 2 < 9 ->
              inthI Q (9 * c.pc + k0) = some (.base (.push (Nr T r) y0)) ->
              inthI Q (9 * c.pc + (k0 + 1)) = some (.base (.push (Nr T r) false)) ->
              inthI Q (9 * c.pc + (k0 + 2)) = some (.base (.jmp (nadr L (c.pc + 1)))) ->
              Exists fun y => IRW m xs Q 3 (9 * c.pc + k0) x2 (nadr L (c.pc + 1)) y /\
                NCorr T L (Cfg.mk (c.pc + 1) (upd c.regs r (false :: c.regs r))) (Cfg.mk (nadr L (c.pc + 1)) y) := by
            intro k0 _ j0 j1 j2
            have t0 := irw_push m xs Q _ (Nr T r) y0 j0 x2
            let x3 := upd x2 (Nr T r) (y0 :: x2 (Nr T r))
            have t1 := irw_push m xs Q _ (Nr T r) false j1 x3
            let y := upd x3 (Nr T r) (false :: x3 (Nr T r))
            have t2 := irw_jmp m xs Q _ _ j2 y
            refine ⟨y, irw_seq m xs Q 1 _ _ _ _ _ _ _ t0 (irw_seq m xs Q 1 1 _ _ _ _ _ _ t1 t2), ?_⟩
            have yo : forall s, Nat.beq s (Nr T r) = false -> y s = x1 s := fun s e => by
              show upd x3 (Nr T r) _ s = _
              rw [upd_other x3 (Nr T r) s _ e]
              show upd x2 (Nr T r) _ s = _
              rw [upd_other x2 (Nr T r) s _ e]
              exact upd_other x1 (Nr T r) s _ e
            refine keep r hr y _ _ rfl hc' (fun r' hr' e => ⟨?_, ?_⟩) ?_ ?_
            · rw [yo r' (nb_lt r' _ (lt_nr T r r' hr'))]; exact x1o r' e
            · rw [yo _ (nr_ne T r r' e)]; exact x1o _ (nb_gt _ r (lt_nr T r' r hr))
            · show y r = upd c.regs r (false :: c.regs r) r
              rw [yo r (nb_lt r _ (lt_nr T r r hr)), upd_same]; exact x1r
            · show upd x3 (Nr T r) (false :: x3 (Nr T r)) (Nr T r) = nrm (upd c.regs r (false :: c.regs r) r)
              rw [upd_same, upd_same]
              show false :: upd x2 (Nr T r) (y0 :: x2 (Nr T r)) (Nr T r) = _
              rw [upd_same]
              show false :: y0 :: upd x1 (Nr T r) n (Nr T r) = _
              rw [upd_same, nrm_false_cons (c.regs r) y0 n e0]
          cases y0 with
          | false =>
            obtain ⟨y, R, hcy⟩ := fin 3 (Nat.le_of_ble_eq_true rfl) ((I 3 l3).trans rfl) ((I 4 l4).trans rfl) ((I 5 l5).trans rfl)
            exact ⟨1 + (1 + 3), Cfg.mk (nadr L (c.pc + 1)) y, le5 5 (Nat.le_refl 5),
              irw_seq m xs Q 1 _ _ _ _ _ _ _ s1 (irw_seq m xs Q 1 3 _ _ _ _ _ _ s2 R), hcy⟩
          | true =>
            obtain ⟨y, R, hcy⟩ := fin 6 (Nat.le_of_ble_eq_true rfl) ((I 6 l6).trans rfl) ((I 7 l7).trans rfl) ((I 8 l8).trans rfl)
            exact ⟨1 + (1 + 3), Cfg.mk (nadr L (c.pc + 1)) y, le5 5 (Nat.le_refl 5),
              irw_seq m xs Q 1 _ _ _ _ _ _ _ s1 (irw_seq m xs Q 1 3 _ _ _ _ _ _ s2 R), hcy⟩
    | pop r e z o =>
      have hr : r < T := hok
      have xr : x r = c.regs r := hc.lo r hr
      have xn : x (Nr T r) = nrm (c.regs r) := hc.nf r hr
      have i0 : inthI Q (9 * c.pc) = some (.base (.pop r (nadr L e) (9 * c.pc + 1) (9 * c.pc + 3))) :=
        (I 0 (Nat.zero_lt_succ _)).trans rfl
      have hs2 : iexec xs c (some (.base (.pop r e z o))) = popTo c r e z o (c.regs r) := rfl
      rw [hs2]
      cases hv : c.regs r with
      | nil =>
        have s1 := irw_pop_nil m xs Q _ r _ _ _ i0 x (by rw [xr, hv])
        exact ⟨1, Cfg.mk (nadr L e) x, le5 1 (Nat.le_of_ble_eq_true rfl), s1, ⟨rfl, hc.lo, hc.nf⟩⟩
      | cons b t =>
        have s1 := irw_pop_cons m xs Q _ r _ _ _ i0 x b t (by rw [xr, hv])
        let x1 := upd x r t
        have x1o : forall s, Nat.beq s r = false -> x1 s = x s := fun s e => upd_other x r s _ e
        have x1n : x1 (Nr T r) = nrm (b :: t) := by rw [x1o _ (nb_gt _ r (lt_nr T r r hr)), xn, hv]
        have hc' : forall r', r' < T -> Nat.beq r' r = false -> (upd c.regs r t) r' = c.regs r' :=
          fun r' _ e => upd_other c.regs r r' _ e
        -- after the pop of r, at k0: pop the normal form once (if not empty), then jump to tg
        have fin : forall (k0 tg : Nat),
            inthI Q (9 * c.pc + k0) = some (.base (.pop (Nr T r) (9 * c.pc + (k0 + 1)) (9 * c.pc + (k0 + 1))
              (9 * c.pc + (k0 + 1)))) ->
            inthI Q (9 * c.pc + (k0 + 1)) = some (.base (.jmp tg)) ->
            Exists fun y => IRW m xs Q 2 (9 * c.pc + k0) x1 tg y /\
              (forall r', r' < T -> y r' = upd c.regs r t r') /\
              (forall r', r' < T -> y (Nr T r') = nrm (upd c.regs r t r')) := by
          intro k0 tg j0 j1
          have clo : forall (y : Nat -> List Bool), (forall s, Nat.beq s (Nr T r) = false -> y s = x1 s) ->
              forall r', r' < T -> y r' = upd c.regs r t r' := fun y hy r' hr' => by
            rw [hy r' (nb_lt r' _ (lt_nr T r r' hr'))]
            cases e' : Nat.beq r' r with
            | true => rw [Found.Pnp1279.eq_of_beq r' r e']; exact (upd_same x r t).trans (upd_same c.regs r t).symm
            | false => rw [x1o r' e', hc' r' hr' e']; exact hc.lo r' hr'
          have cnf : forall (y : Nat -> List Bool), (forall s, Nat.beq s (Nr T r) = false -> y s = x1 s) ->
              forall r', r' < T -> Nat.beq r' r = false -> y (Nr T r') = nrm (upd c.regs r t r') := fun y hy r' hr' e' => by
            rw [hy _ (nr_ne T r r' e'), x1o _ (nb_gt _ r (lt_nr T r' r hr)), hc' r' hr' e']; exact hc.nf r' hr'
          cases nrm_tl b t with
          | inl q =>
            have t0 := irw_pop_nil m xs Q _ (Nr T r) _ _ _ j0 x1 (by rw [x1n]; exact q.1)
            have t1 := irw_jmp m xs Q _ _ j1 x1
            refine ⟨x1, irw_seq m xs Q 1 1 _ _ _ _ _ _ t0 t1, clo x1 (fun _ _ => rfl), fun r' hr' => ?_⟩
            cases e' : Nat.beq r' r with
            | true => rw [Found.Pnp1279.eq_of_beq r' r e', upd_same, x1n, q.1, q.2]
            | false => exact cnf x1 (fun _ _ => rfl) r' hr' e'
          | inr q =>
            obtain ⟨y0, hy0⟩ := q
            have t0 := irw_pop_cons m xs Q _ (Nr T r) _ _ _ j0 x1 y0 (nrm t) (by rw [x1n]; exact hy0)
            have t0' : IRW m xs Q 1 (9 * c.pc + k0) x1 (9 * c.pc + (k0 + 1)) (upd x1 (Nr T r) (nrm t)) := by
              cases y0 <;> exact t0
            have t1 := irw_jmp m xs Q _ _ j1 (upd x1 (Nr T r) (nrm t))
            have yo : forall s, Nat.beq s (Nr T r) = false -> upd x1 (Nr T r) (nrm t) s = x1 s :=
              fun s e' => upd_other x1 (Nr T r) s _ e'
            refine ⟨upd x1 (Nr T r) (nrm t), irw_seq m xs Q 1 1 _ _ _ _ _ _ t0' t1, clo _ yo, fun r' hr' => ?_⟩
            cases e' : Nat.beq r' r with
            | true => rw [Found.Pnp1279.eq_of_beq r' r e', upd_same, upd_same]
            | false => exact cnf _ yo r' hr' e'
        cases b with
        | false =>
          obtain ⟨y, R, ylo, ynf⟩ := fin 1 (nadr L z) ((I 1 l1).trans rfl) ((I 2 l2).trans rfl)
          exact ⟨1 + 2, Cfg.mk (nadr L z) y, le5 3 (Nat.le_of_ble_eq_true rfl),
            irw_seq m xs Q 1 2 _ _ _ _ _ _ s1 R, ⟨rfl, ylo, ynf⟩⟩
        | true =>
          obtain ⟨y, R, ylo, ynf⟩ := fin 3 (nadr L o) ((I 3 l3).trans rfl) ((I 4 l4).trans rfl)
          exact ⟨1 + 2, Cfg.mk (nadr L o) y, le5 3 (Nat.le_of_ble_eq_true rfl),
            irw_seq m xs Q 1 2 _ _ _ _ _ _ s1 R, ⟨rfl, ylo, ynf⟩⟩
    | jmp l =>
      have i0 : inthI Q (9 * c.pc) = some (.base (.jmp (nadr L l))) := (I 0 (Nat.zero_lt_succ _)).trans rfl
      exact ⟨1, Cfg.mk (nadr L l) x, le5 1 (Nat.le_of_ble_eq_true rfl), irw_jmp m xs Q _ _ i0 x, ⟨rfl, hc.lo, hc.nf⟩⟩
  | rdx k i e z o =>
    have hi : i < T := hok
    have i0 : inthI Q (9 * c.pc) = some (.rdx k (Nr T i) (nadr L e) (nadr L z) (nadr L o)) :=
      (I 0 (Nat.zero_lt_succ _)).trans rfl
    have s1 := irw_rdx m xs Q _ k (Nr T i) _ _ _ i0 x
    rw [out_nrm m xs hx x k (Nr T i) (c.regs i) (hc.nf i hi)] at s1
    have hs3 : iexec xs c (some (.rdx k i e z o)) = (match strAt xs k (binV (c.regs i)) with
      | none => Cfg.mk e c.regs | some false => Cfg.mk z c.regs | some true => Cfg.mk o c.regs) := rfl
    rw [hs3]
    cases hv : strAt xs k (binV (c.regs i)) with
    | none =>
      rw [hv] at s1
      exact ⟨1, Cfg.mk (nadr L e) x, le5 1 (Nat.le_of_ble_eq_true rfl), s1, ⟨rfl, hc.lo, hc.nf⟩⟩
    | some b =>
      cases b with
      | false =>
        rw [hv] at s1
        exact ⟨1, Cfg.mk (nadr L z) x, le5 1 (Nat.le_of_ble_eq_true rfl), s1, ⟨rfl, hc.lo, hc.nf⟩⟩
      | true =>
        rw [hv] at s1
        exact ⟨1, Cfg.mk (nadr L o) x, le5 1 (Nat.le_of_ble_eq_true rfl), s1, ⟨rfl, hc.lo, hc.nf⟩⟩

end Found.Pnp1310

#print axioms Found.Pnp1310.nrm_true
#print axioms Found.Pnp1310.nrm_false_nil
#print axioms Found.Pnp1310.nrm_false_cons
#print axioms Found.Pnp1310.nrm_tl
#print axioms Found.Pnp1310.lt_nr
#print axioms Found.Pnp1310.nr_ne
#print axioms Found.Pnp1310.out_nrm
#print axioms Found.Pnp1310.le5
#print axioms Found.Pnp1310.nstep

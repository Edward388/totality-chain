/-
  T330 piece 1305. found/Pnp1305 -- one step of the short-read machine is one block (route (a)-2,
  step (viii), PNP_MAP note 91 progress 42: a configuration c of the short-read machine of P and a
  configuration d of a program Q that holds the clocked short-read translation of P (Pnp1304)
  correspond (SCorr) when d.pc is the address of block c.pc, the registers below T agree, and for
  every simulated register r the counters hold a ones above and b ones below with b + |r| = m + a and
  a = 0 or b = 0 (Cnt: a = |r| - m when |r| >= m, b = m - |r| otherwise). If the instructions of P use
  registers below T (SOk) and the clock T holds one more bit, then Q runs the block of the current
  instruction in at most 5 steps to a configuration that corresponds to istepW of c, with the bit used
  up, and every register from 3 T + 1 on is untouched (sstep). The counters make the test 'at most m
  bits' a single pop).

  Cnt, SCorr, SOk; nb_lt, nb_gt, lt_ab, lt_be, t_ab, t_be, ab_be, beq_addR, cnt_push_nil,
  cnt_push_cons, cnt_pop_nil, cnt_pop_cons, cnt_short, cnt_long, cnt_top, hiR, hiT, hiA, hiB, sstep.
    * Cnt, SCorr, SOk; cnt_short, cnt_long, sstep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1304
import found.Pnp1237
import found.Pnp801

namespace Found.Pnp1305

open Found.Pnp20 (Ins Cfg upd upd_same upd_other exec popTo)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (outW iexecW istepW out_eq dp_long)
open Found.Pnp1234 (dp)
open Found.Pnp1304 (PlacedAt wBlk wBody adr mnL mn_lt len_wBlk Ab Be)

/-- Counters of a register l: a ones above m, b ones below m. -/
def Cnt (m : Nat) (l u v : List Bool) : Prop :=
  Exists fun a => Exists fun b => u = onesL a /\ v = onesL b /\ b + l.length = m + a /\ (a = 0 \/ b = 0)

structure SCorr (T m w L : Nat) (c d : Cfg) : Prop where
  pc : d.pc = adr w L c.pc
  lo : forall r, r < T -> d.regs r = c.regs r
  cnt : forall r, r < T -> Cnt m (c.regs r) (d.regs (Ab T r)) (d.regs (Be T r))

def SOk (T : Nat) : IIns -> Prop
  | .base (.push r _) => r < T
  | .base (.pop r _ _ _) => r < T
  | .base (.jmp _) => True
  | .rdx _ i _ _ _ => i < T

theorem nb_lt (a b : Nat) (h : a < b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => rw [Found.Pnp1279.eq_of_beq a b e] at h; exact absurd h (Nat.lt_irrefl b)

theorem nb_gt (a b : Nat) (h : b < a) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => rw [Found.Pnp1279.eq_of_beq a b e] at h; exact absurd h (Nat.lt_irrefl b)

theorem lt_ab (T r r' : Nat) (h : r < T) : r < Ab T r' :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt h) (Nat.le_add_left (T + 1) r')

theorem lt_be (T r r' : Nat) (h : r < T) : r < Be T r' :=
  Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_trans (Nat.le_add_left T T) (Nat.le_succ (T + T))) (Nat.le_add_left (T + T + 1) r'))

theorem t_ab (T r : Nat) : T < Ab T r := Nat.lt_of_lt_of_le (Nat.lt_succ_self T) (Nat.le_add_left (T + 1) r)

theorem t_be (T r : Nat) : T < Be T r :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left T T)) (Nat.le_add_left (T + T + 1) r)

theorem ab_be (T r r' : Nat) (h : r < T) : Ab T r < Be T r' := by
  have e : r + (T + 1) = r + 1 + T := (Nat.add_right_comm r 1 T).symm
  have h1 : Ab T r <= T + T := by
    show r + (T + 1) <= T + T
    rw [e]; exact Nat.add_le_add_right h T
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self (T + T)) (Nat.le_add_left (T + T + 1) r'))

theorem beq_addR : forall (T a b : Nat), Nat.beq (a + T) (b + T) = Nat.beq a b
  | 0, _, _ => rfl
  | T + 1, a, b => beq_addR T a b

theorem cnt_push_nil (m : Nat) (b : Bool) (l u : List Bool) (h : Cnt m l u []) : Cnt m (b :: l) (true :: u) [] :=
  match h with
  | ⟨a, 0, hu, _, he, _⟩ => ⟨a + 1, 0, by rw [hu]; rfl, rfl, congrArg Nat.succ he, Or.inr rfl⟩
  | ⟨_, _ + 1, _, hv, _, _⟩ => nomatch hv

theorem cnt_push_cons (m : Nat) (b x : Bool) (l u v : List Bool) (h : Cnt m l u (x :: v)) : Cnt m (b :: l) u v :=
  match h with
  | ⟨_, 0, _, hv, _, _⟩ => nomatch hv
  | ⟨0, b' + 1, hu, hv, he, _⟩ => ⟨0, b', hu, by cases hv; rfl, by
      show b' + (l.length + 1) = m + 0
      rw [<- Nat.add_assoc, Nat.add_right_comm]; exact he, Or.inl rfl⟩
  | ⟨_ + 1, _ + 1, _, _, _, ho⟩ => match ho with
    | Or.inl q => nomatch q
    | Or.inr q => nomatch q

theorem cnt_pop_nil (m : Nat) (x : Bool) (l v : List Bool) (h : Cnt m (x :: l) [] v) : Cnt m l [] (true :: v) :=
  match h with
  | ⟨0, b, _, hv, he, _⟩ => ⟨0, b + 1, rfl, by rw [hv]; rfl, by
      rw [Nat.add_right_comm]; exact he, Or.inl rfl⟩
  | ⟨_ + 1, _, hu, _, _, _⟩ => nomatch hu

theorem cnt_pop_cons (m : Nat) (x y : Bool) (l u v : List Bool) (h : Cnt m (x :: l) (y :: u) v) : Cnt m l u v :=
  match h with
  | ⟨0, _, hu, _, _, _⟩ => nomatch hu
  | ⟨a + 1, 0, hu, hv, he, _⟩ => ⟨a, 0, by cases hu; rfl, hv, Nat.succ.inj he, Or.inr rfl⟩
  | ⟨_ + 1, _ + 1, _, _, _, ho⟩ => match ho with
    | Or.inl q => nomatch q
    | Or.inr q => nomatch q

/-- An empty above counter: at most m bits. -/
theorem cnt_short (m : Nat) (l v : List Bool) (h : Cnt m l [] v) : l.length <= m :=
  match h with
  | ⟨0, b, _, _, he, _⟩ => Nat.le_trans (Nat.le_add_left l.length b) (Nat.le_of_eq he)
  | ⟨_ + 1, _, hu, _, _, _⟩ => nomatch hu

/-- A nonempty above counter: more than m bits, and its top is a one. -/
theorem cnt_long (m : Nat) (y : Bool) (l u v : List Bool) (h : Cnt m l (y :: u) v) : m + 1 <= l.length :=
  match h with
  | ⟨0, _, hu, _, _, _⟩ => nomatch hu
  | ⟨a + 1, 0, _, _, he, _⟩ => by
      have e : 0 + l.length = l.length := Nat.zero_add _
      rw [<- e, he]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le a)) m
  | ⟨_ + 1, _ + 1, _, _, _, ho⟩ => match ho with
    | Or.inl q => nomatch q
    | Or.inr q => nomatch q

theorem cnt_top (m : Nat) (y : Bool) (l u v : List Bool) (h : Cnt m l (y :: u) v) : y = true :=
  match h with
  | ⟨0, _, hu, _, _, _⟩ => nomatch hu
  | ⟨_ + 1, _, hu, _, _, _⟩ => by cases hu; rfl

theorem cnt_be (m : Nat) (x : Bool) (l u v : List Bool) (h : Cnt m l u (x :: v)) : x = true :=
  match h with
  | ⟨_, 0, _, hv, _, _⟩ => nomatch hv
  | ⟨_, _ + 1, _, hv, _, _⟩ => by cases hv; rfl

theorem le5 (n : Nat) (h : n <= 5) : n <= 5 := h

theorem hiR (T r i : Nat) (hr : r < T) (hi : 3 * T + 1 <= i) : Nat.beq i r = false :=
  nb_gt i r (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hr (Nat.le_trans (Nat.le_add_right T (T + T)) (Nat.le_of_eq
    (by lib_nat) |> fun h => Nat.le_trans h (Nat.le_succ _)))) hi)

theorem hiT (T i : Nat) (hi : 3 * T + 1 <= i) : Nat.beq i T = false :=
  nb_gt i T (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right T (T + T)) (Nat.le_of_eq (by lib_nat)))) hi)

theorem hiA (T r i : Nat) (hr : r < T) (hi : 3 * T + 1 <= i) : Nat.beq i (Ab T r) = false := by
  apply nb_gt
  have h : Ab T r < 3 * T + 1 := by
    show r + (T + 1) < 3 * T + 1
    have e : 3 * T + 1 = T + (T + 1) + T := by lib_nat
    rw [e]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hr _) (Nat.le_add_right _ _)
  exact Nat.lt_of_lt_of_le h hi

theorem hiB (T r i : Nat) (hr : r < T) (hi : 3 * T + 1 <= i) : Nat.beq i (Be T r) = false := by
  apply nb_gt
  have h : Be T r < 3 * T + 1 := by
    show r + (T + T + 1) < 3 * T + 1
    have e : 3 * T + 1 = T + (T + T + 1) := by lib_nat
    rw [e]; exact Nat.add_lt_add_right hr _
  exact Nat.lt_of_lt_of_le h hi

/-- One step of the short-read machine is one block of Q. -/
theorem sstep (xs : List (List Bool)) (Q : List IIns) (T m w E L : Nat) (P : List IIns)
    (hQ : forall n ins, inthI P n = some ins -> PlacedAt Q (w + 8 * n) (wBlk T T E w L n ins))
    (c d : Cfg) (ins : IIns) (hins : inthI P c.pc = some ins) (hlt : c.pc < L) (hok : SOk T ins)
    (hc : SCorr T m w L c d) (cl : List Bool) (hclk : d.regs T = true :: cl) :
    Exists fun N => Exists fun d' : Cfg => N <= 5 /\ IRuns xs Q N d.pc d.regs d'.pc d'.regs /\
      SCorr T m w L (istepW m xs P c) d' /\ d'.regs T = cl /\
      (forall i, 3 * T + 1 <= i -> d'.regs i = d.regs i) := by
  have hp := hQ c.pc ins hins
  have I : forall j, j < 8 -> inthI Q (w + 8 * c.pc + j) = inthI (wBlk T T E w L c.pc ins) j :=
    fun j hj => hp j (by rw [len_wBlk]; exact hj)
  have i0 : inthI Q (w + 8 * c.pc) = some (.base (.pop T E (w + 8 * c.pc + 1) (w + 8 * c.pc + 1))) :=
    (I 0 (Nat.zero_lt_succ _)).trans rfl
  have s0 := irun1_pop_cons xs Q _ T E _ _ i0 d.regs true cl hclk
  let x1 := upd d.regs T cl
  have s1 : IRuns xs Q 1 d.pc d.regs (w + 8 * c.pc + 1) x1 := by
    rw [hc.pc]; show IRuns xs Q 1 (w + 8 * mnL c.pc L) _ _ _; rw [mn_lt c.pc L hlt]; exact s0
  have x1c : x1 T = cl := upd_same d.regs T cl
  have x1h : forall i, 3 * T + 1 <= i -> x1 i = d.regs i := fun i hi => upd_other d.regs T i cl (hiT T i hi)
  have x1lo : forall r, r < T -> x1 r = c.regs r := fun r hr => by
    show upd d.regs T cl r = _
    rw [upd_other d.regs T r cl (nb_lt r T hr)]; exact hc.lo r hr
  have x1a : forall r, x1 (Ab T r) = d.regs (Ab T r) := fun r => upd_other d.regs T _ cl (nb_gt _ T (t_ab T r))
  have x1b : forall r, x1 (Be T r) = d.regs (Be T r) := fun r => upd_other d.regs T _ cl (nb_gt _ T (t_be T r))
  have kc : forall r', r' < T -> Cnt m (c.regs r') (x1 (Ab T r')) (x1 (Be T r')) := fun r' hr' => by
    rw [x1a, x1b]; exact hc.cnt r' hr'
  have hs : istepW m xs P c = iexecW m xs c (some ins) := by
    show iexecW m xs c (inthI P c.pc) = _; rw [hins]
  rw [hs]
  have l12 : 1 < 8 := Nat.le_of_ble_eq_true rfl
  have l22 : 2 < 8 := Nat.le_of_ble_eq_true rfl
  have l32 : 3 < 8 := Nat.le_of_ble_eq_true rfl
  have l42 : 4 < 8 := Nat.le_of_ble_eq_true rfl
  have l52 : 5 < 8 := Nat.le_of_ble_eq_true rfl
  have l62 : 6 < 8 := Nat.le_of_ble_eq_true rfl
  have l72 : 7 < 8 := Nat.le_of_ble_eq_true rfl
  cases ins with
  | base ins0 =>
    cases ins0 with
    | push r b =>
      have hr : r < T := hok
      have i1 : inthI Q (w + 8 * c.pc + 1) = some (.base (.push r b)) := (I 1 l12).trans rfl
      have i2 : inthI Q (w + 8 * c.pc + 2) =
          some (.base (.pop (Be T r) (w + 8 * c.pc + 3) (w + 8 * c.pc + 4) (w + 8 * c.pc + 4))) := (I 2 l22).trans rfl
      have i3 : inthI Q (w + 8 * c.pc + 3) = some (.base (.push (Ab T r) true)) := (I 3 l32).trans rfl
      have i4 : inthI Q (w + 8 * c.pc + 4) = some (.base (.jmp (adr w L (c.pc + 1)))) := (I 4 l42).trans rfl
      have s2 := irun1_push xs Q _ r b i1 x1
      let x2 := upd x1 r (b :: x1 r)
      have x2r : forall r', Nat.beq r' r = false -> x2 r' = x1 r' := fun r' h => upd_other x1 r r' _ h
      have x2b : x2 (Be T r) = d.regs (Be T r) := by rw [x2r _ (nb_gt _ r (lt_be T r r hr))]; exact x1b r
      have nc : forall r', r' < T -> Nat.beq r' r = false ->
          Cnt m (upd c.regs r (b :: c.regs r) r') (d.regs (Ab T r')) (d.regs (Be T r')) := fun r' hr' h => by
        rw [upd_other c.regs r r' _ h]; exact hc.cnt r' hr'
      have clo : forall r', r' < T -> x2 r' = upd c.regs r (b :: c.regs r) r' := fun r' hr' => by
        cases e : Nat.beq r' r with
        | true =>
          rw [Found.Pnp1279.eq_of_beq r' r e]
          exact (upd_same x1 r _).trans ((congrArg (fun q => b :: q) (x1lo r hr)).trans (upd_same c.regs r _).symm)
        | false => rw [x2r r' e, upd_other c.regs r r' _ e]; exact x1lo r' hr'
      have c0 := hc.cnt r hr
      cases hv : d.regs (Be T r) with
      | nil =>
        have s3 := irun1_pop_nil xs Q _ (Be T r) _ _ _ i2 x2 (by rw [x2b, hv])
        have s4 := irun1_push xs Q _ (Ab T r) true i3 x2
        have s5 := irun1_jmp xs Q _ _ i4 (upd x2 (Ab T r) (true :: x2 (Ab T r)))
        let y := upd x2 (Ab T r) (true :: x2 (Ab T r))
        refine ⟨1 + (1 + (1 + (1 + 1))), Cfg.mk (adr w L (c.pc + 1)) y, le5 5 (Nat.le_refl 5),
          iruns_seq xs Q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs Q 1 _ _ _ _ _ _ _ s2
            (iruns_seq xs Q 1 _ _ _ _ _ _ _ s3 (iruns_seq xs Q 1 1 _ _ _ _ _ _ s4 s5))), ?_, ?_, ?_⟩
        · refine ⟨rfl, fun r' hr' => ?_, fun r' hr' => ?_⟩
          · show upd x2 (Ab T r) _ r' = _
            rw [upd_other x2 (Ab T r) r' _ (nb_lt r' _ (lt_ab T r' r hr'))]; exact clo r' hr'
          · show Cnt m (upd c.regs r (b :: c.regs r) r') (upd x2 (Ab T r) _ (Ab T r')) (upd x2 (Ab T r) _ (Be T r'))
            rw [upd_other x2 (Ab T r) (Be T r') _ (nb_gt _ _ (ab_be T r r' hr))]
            cases e : Nat.beq r' r with
            | true =>
              rw [Found.Pnp1279.eq_of_beq r' r e, upd_same, upd_same, x2b, hv]
              have q : x2 (Ab T r) = d.regs (Ab T r) := by rw [x2r _ (nb_gt _ r (lt_ab T r r hr))]; exact x1a r
              rw [q]; rw [hv] at c0; exact cnt_push_nil m b _ _ c0
            | false =>
              have ea : Nat.beq (Ab T r') (Ab T r) = false := by
                show Nat.beq (r' + (T + 1)) (r + (T + 1)) = false; rw [beq_addR]; exact e
              rw [upd_other x2 (Ab T r) (Ab T r') _ ea, x2r _ (nb_gt _ r (lt_ab T r r' hr)),
                x2r _ (nb_gt _ r (lt_be T r r' hr)), x1a, x1b]
              exact nc r' hr' e
        · show upd x2 (Ab T r) _ T = cl
          rw [upd_other x2 (Ab T r) T _ (nb_lt T _ (t_ab T r)), x2r T (nb_gt T r hr)]; exact x1c
        · intro i hi
          show upd x2 (Ab T r) _ i = _
          rw [upd_other x2 (Ab T r) i _ (hiA T r i hr hi), x2r i (hiR T r i hr hi)]; exact x1h i hi
      | cons x v =>
        have hx : x = true := cnt_be m x _ _ _ (by rw [hv] at c0; exact c0)
        have s3 := irun1_pop_cons xs Q _ (Be T r) _ _ _ i2 x2 x v (by rw [x2b, hv])
        let y := upd x2 (Be T r) v
        have s4 := irun1_jmp xs Q _ _ i4 y
        have s3' : IRuns xs Q 1 (w + 8 * c.pc + 2) x2 (w + 8 * c.pc + 4) y := by
          rw [hx] at s3; exact s3
        refine ⟨1 + (1 + (1 + 1)), Cfg.mk (adr w L (c.pc + 1)) y, le5 4 (Nat.le_succ 4),
          iruns_seq xs Q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs Q 1 _ _ _ _ _ _ _ s2
            (iruns_seq xs Q 1 1 _ _ _ _ _ _ s3' s4)), ?_, ?_, ?_⟩
        · refine ⟨rfl, fun r' hr' => ?_, fun r' hr' => ?_⟩
          · show upd x2 (Be T r) v r' = _
            rw [upd_other x2 (Be T r) r' _ (nb_lt r' _ (lt_be T r' r hr'))]; exact clo r' hr'
          · show Cnt m (upd c.regs r (b :: c.regs r) r') (upd x2 (Be T r) v (Ab T r')) (upd x2 (Be T r) v (Be T r'))
            rw [upd_other x2 (Be T r) (Ab T r') v (nb_lt _ _ (ab_be T r' r hr'))]
            cases e : Nat.beq r' r with
            | true =>
              rw [Found.Pnp1279.eq_of_beq r' r e, upd_same, upd_same]
              have q : x2 (Ab T r) = d.regs (Ab T r) := by rw [x2r _ (nb_gt _ r (lt_ab T r r hr))]; exact x1a r
              rw [q]; rw [hv] at c0; exact cnt_push_cons m b x _ _ v c0
            | false =>
              have eb : Nat.beq (Be T r') (Be T r) = false := by
                show Nat.beq (r' + (T + T + 1)) (r + (T + T + 1)) = false; rw [beq_addR]; exact e
              rw [upd_other x2 (Be T r) (Be T r') v eb, x2r _ (nb_gt _ r (lt_ab T r r' hr)),
                x2r _ (nb_gt _ r (lt_be T r r' hr)), x1a, x1b]
              exact nc r' hr' e
        · show upd x2 (Be T r) v T = cl
          rw [upd_other x2 (Be T r) T v (nb_lt T _ (t_be T r)), x2r T (nb_gt T r hr)]; exact x1c
        · intro i hi
          show upd x2 (Be T r) v i = _
          rw [upd_other x2 (Be T r) i v (hiB T r i hr hi), x2r i (hiR T r i hr hi)]; exact x1h i hi
    | pop r e z o =>
      have hr : r < T := hok
      have i1 : inthI Q (w + 8 * c.pc + 1) =
          some (.base (.pop r (adr w L e) (w + 8 * c.pc + 2) (w + 8 * c.pc + 5))) := (I 1 l12).trans rfl
      have xr : x1 r = c.regs r := x1lo r hr
      have hs2 : iexecW m xs c (some (.base (.pop r e z o))) = popTo c r e z o (c.regs r) := rfl
      rw [hs2]
      have c0 := hc.cnt r hr
      cases hv : c.regs r with
      | nil =>
        have s2 := irun1_pop_nil xs Q _ r _ _ _ i1 x1 (by rw [xr, hv])
        refine ⟨1 + 1, Cfg.mk (adr w L e) x1, le5 2 (Nat.le_of_ble_eq_true rfl), iruns_seq xs Q 1 1 _ _ _ _ _ _ s1 s2,
          ⟨rfl, x1lo, kc⟩, x1c, x1h⟩
      | cons b t =>
        rw [hv] at c0
        have s2 := irun1_pop_cons xs Q _ r _ _ _ i1 x1 b t (by rw [xr, hv])
        let x2 := upd x1 r t
        have x2r : forall r', Nat.beq r' r = false -> x2 r' = x1 r' := fun r' h => upd_other x1 r r' _ h
        have x2a : x2 (Ab T r) = d.regs (Ab T r) := by rw [x2r _ (nb_gt _ r (lt_ab T r r hr))]; exact x1a r
        have x2b : x2 (Be T r) = d.regs (Be T r) := by rw [x2r _ (nb_gt _ r (lt_be T r r hr))]; exact x1b r
        have clo : forall r', r' < T -> x2 r' = upd c.regs r t r' := fun r' hr' => by
          cases e' : Nat.beq r' r with
          | true => rw [Found.Pnp1279.eq_of_beq r' r e']; exact (upd_same x1 r t).trans (upd_same c.regs r t).symm
          | false => rw [x2r r' e', upd_other c.regs r r' _ e']; exact x1lo r' hr'
        have nc : forall r', r' < T -> Nat.beq r' r = false ->
            Cnt m (upd c.regs r t r') (x2 (Ab T r')) (x2 (Be T r')) := fun r' hr' h => by
          rw [upd_other c.regs r r' _ h, x2r _ (nb_gt _ r (lt_ab T r r' hr)), x2r _ (nb_gt _ r (lt_be T r r' hr)), x1a, x1b]
          exact hc.cnt r' hr'
        have x2c : x2 T = cl := by rw [x2r T (nb_gt T r hr)]; exact x1c
        -- the counter update after the pop, entered at o1 = w + 8 c.pc + k1, jumping at the end to tg
        have fin : forall (k1 : Nat) (tg : Nat),
            inthI Q (w + 8 * c.pc + k1) = some (.base (.pop (Ab T r) (w + 8 * c.pc + (k1 + 1)) (w + 8 * c.pc + (k1 + 2))
              (w + 8 * c.pc + (k1 + 2)))) ->
            inthI Q (w + 8 * c.pc + (k1 + 1)) = some (.base (.push (Be T r) true)) ->
            inthI Q (w + 8 * c.pc + (k1 + 2)) = some (.base (.jmp tg)) ->
            Exists fun N => Exists fun y => N <= 3 /\ IRuns xs Q N (w + 8 * c.pc + k1) x2 tg y /\
              (forall r', r' < T -> y r' = upd c.regs r t r') /\
              (forall r', r' < T -> Cnt m (upd c.regs r t r') (y (Ab T r')) (y (Be T r'))) /\ y T = cl /\
              (forall i, 3 * T + 1 <= i -> y i = x2 i) := by
          intro k1 tg j1 j2 j3
          cases ha : d.regs (Ab T r) with
          | nil =>
            have t1 := irun1_pop_nil xs Q _ (Ab T r) _ _ _ j1 x2 (by rw [x2a, ha])
            have t2 := irun1_push xs Q _ (Be T r) true j2 x2
            have t3 := irun1_jmp xs Q _ _ j3 (upd x2 (Be T r) (true :: x2 (Be T r)))
            refine ⟨1 + (1 + 1), upd x2 (Be T r) (true :: x2 (Be T r)), Nat.le_refl 3,
              iruns_seq xs Q 1 _ _ _ _ _ _ _ t1 (iruns_seq xs Q 1 1 _ _ _ _ _ _ t2 t3), fun r' hr' => ?_, fun r' hr' => ?_, ?_,
              fun i hi => upd_other x2 (Be T r) i _ (hiB T r i hr hi)⟩
            · rw [upd_other x2 (Be T r) r' _ (nb_lt r' _ (lt_be T r' r hr'))]; exact clo r' hr'
            · rw [upd_other x2 (Be T r) (Ab T r') _ (nb_lt _ _ (ab_be T r' r hr'))]
              cases e' : Nat.beq r' r with
              | true =>
                rw [Found.Pnp1279.eq_of_beq r' r e', upd_same, upd_same, x2a, x2b, ha]
                rw [ha] at c0; exact cnt_pop_nil m b t _ c0
              | false =>
                have eb : Nat.beq (Be T r') (Be T r) = false := by
                  show Nat.beq (r' + (T + T + 1)) (r + (T + T + 1)) = false; rw [beq_addR]; exact e'
                rw [upd_other x2 (Be T r) (Be T r') _ eb]; exact nc r' hr' e'
            · rw [upd_other x2 (Be T r) T _ (nb_lt T _ (t_be T r))]; exact x2c
          | cons y0 u =>
            have t1 := irun1_pop_cons xs Q _ (Ab T r) _ _ _ j1 x2 y0 u (by rw [x2a, ha])
            have t1' : IRuns xs Q 1 (w + 8 * c.pc + k1) x2 (w + 8 * c.pc + (k1 + 2)) (upd x2 (Ab T r) u) := by
              cases y0 <;> exact t1
            have t3 := irun1_jmp xs Q _ _ j3 (upd x2 (Ab T r) u)
            refine ⟨1 + 1, upd x2 (Ab T r) u, Nat.le_succ_of_le (Nat.le_refl 2),
              iruns_seq xs Q 1 1 _ _ _ _ _ _ t1' t3, fun r' hr' => ?_, fun r' hr' => ?_, ?_,
              fun i hi => upd_other x2 (Ab T r) i _ (hiA T r i hr hi)⟩
            · rw [upd_other x2 (Ab T r) r' _ (nb_lt r' _ (lt_ab T r' r hr'))]; exact clo r' hr'
            · rw [upd_other x2 (Ab T r) (Be T r') _ (nb_gt _ _ (ab_be T r r' hr))]
              cases e' : Nat.beq r' r with
              | true =>
                rw [Found.Pnp1279.eq_of_beq r' r e', upd_same, upd_same, x2b]
                rw [ha] at c0; exact cnt_pop_cons m b y0 t u _ c0
              | false =>
                have ea : Nat.beq (Ab T r') (Ab T r) = false := by
                  show Nat.beq (r' + (T + 1)) (r + (T + 1)) = false; rw [beq_addR]; exact e'
                rw [upd_other x2 (Ab T r) (Ab T r') _ ea]; exact nc r' hr' e'
            · rw [upd_other x2 (Ab T r) T _ (nb_lt T _ (t_ab T r))]; exact x2c
        cases b with
        | false =>
          obtain ⟨N, y, hN, R, ylo, ycnt, yc, yh⟩ := fin 2 (adr w L z) ((I 2 l22).trans rfl) ((I 3 l32).trans rfl) ((I 4 l42).trans rfl)
          refine ⟨1 + (1 + N), Cfg.mk (adr w L z) y, Nat.add_le_add_left (Nat.add_le_add_left hN 1) 1,
            iruns_seq xs Q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs Q 1 N _ _ _ _ _ _ s2 R), ⟨rfl, ylo, ycnt⟩, yc,
            fun i hi => (yh i hi).trans ((x2r i (hiR T r i hr hi)).trans (x1h i hi))⟩
        | true =>
          obtain ⟨N, y, hN, R, ylo, ycnt, yc, yh⟩ := fin 5 (adr w L o) ((I 5 l52).trans rfl) ((I 6 l62).trans rfl) ((I 7 l72).trans rfl)
          refine ⟨1 + (1 + N), Cfg.mk (adr w L o) y, Nat.add_le_add_left (Nat.add_le_add_left hN 1) 1,
            iruns_seq xs Q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs Q 1 N _ _ _ _ _ _ s2 R), ⟨rfl, ylo, ycnt⟩, yc,
            fun i hi => (yh i hi).trans ((x2r i (hiR T r i hr hi)).trans (x1h i hi))⟩
    | jmp l =>
      have i1 : inthI Q (w + 8 * c.pc + 1) = some (.base (.jmp (adr w L l))) := (I 1 l12).trans rfl
      have s2 := irun1_jmp xs Q _ _ i1 x1
      exact ⟨1 + 1, Cfg.mk (adr w L l) x1, le5 2 (Nat.le_of_ble_eq_true rfl), iruns_seq xs Q 1 1 _ _ _ _ _ _ s1 s2,
        ⟨rfl, x1lo, kc⟩, x1c, x1h⟩
  | rdx k i e z o =>
    have hi : i < T := hok
    have i1 : inthI Q (w + 8 * c.pc + 1) =
        some (.base (.pop (Ab T i) (w + 8 * c.pc + 2) (w + 8 * c.pc + 3) (w + 8 * c.pc + 3))) := (I 1 l12).trans rfl
    have i2 : inthI Q (w + 8 * c.pc + 2) = some (.rdx k i (adr w L e) (adr w L z) (adr w L o)) := (I 2 l22).trans rfl
    have i3 : inthI Q (w + 8 * c.pc + 3) = some (.base (.push (Ab T i) true)) := (I 3 l32).trans rfl
    have i4 : inthI Q (w + 8 * c.pc + 4) = some (.base (.jmp (adr w L e))) := (I 4 l42).trans rfl
    have c0 := hc.cnt i hi
    have hs3 : iexecW m xs c (some (.rdx k i e z o)) = (match outW m xs c.regs k i with
      | none => Cfg.mk e c.regs | some false => Cfg.mk z c.regs | some true => Cfg.mk o c.regs) := rfl
    rw [hs3]
    cases ha : d.regs (Ab T i) with
    | nil =>
      have s2 := irun1_pop_nil xs Q _ (Ab T i) _ _ _ i1 x1 (by rw [x1a, ha])
      have s3 := irun1_rdx xs Q _ k i _ _ _ i2 x1
      rw [ha] at c0
      have ho : strAt xs k (binV (x1 i)) = outW m xs c.regs k i := by
        rw [x1lo i hi]; exact out_eq m xs c.regs k i (cnt_short m _ _ c0)
      rw [ho] at s3
      have R := iruns_seq xs Q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs Q 1 1 _ _ _ _ _ _ s2 s3)
      cases hv : outW m xs c.regs k i with
      | none =>
        rw [hv] at R
        exact ⟨1 + (1 + 1), Cfg.mk (adr w L e) x1, le5 3 (Nat.le_of_ble_eq_true rfl), R, ⟨rfl, x1lo, kc⟩, x1c, x1h⟩
      | some b =>
        cases b with
        | false =>
          rw [hv] at R
          exact ⟨1 + (1 + 1), Cfg.mk (adr w L z) x1, le5 3 (Nat.le_of_ble_eq_true rfl), R, ⟨rfl, x1lo, kc⟩, x1c, x1h⟩
        | true =>
          rw [hv] at R
          exact ⟨1 + (1 + 1), Cfg.mk (adr w L o) x1, le5 3 (Nat.le_of_ble_eq_true rfl), R, ⟨rfl, x1lo, kc⟩, x1c, x1h⟩
    | cons y0 u =>
      rw [ha] at c0
      have hy : y0 = true := cnt_top m y0 _ _ _ c0
      have hlong := cnt_long m y0 _ _ _ c0
      have hn : outW m xs c.regs k i = none := by
        obtain ⟨a1, t1, e1⟩ := dp_long m (c.regs i) hlong
        show (match dp m (c.regs i) with
          | [] => strAt xs k (binV (c.regs i))
          | _ :: _ => none) = none
        rw [e1]
      rw [hn]
      have s2 := irun1_pop_cons xs Q _ (Ab T i) _ _ _ i1 x1 y0 u (by rw [x1a, ha])
      have s2' : IRuns xs Q 1 (w + 8 * c.pc + 1) x1 (w + 8 * c.pc + 3) (upd x1 (Ab T i) u) := by
        cases y0 <;> exact s2
      let x2 := upd x1 (Ab T i) u
      have s3 := irun1_push xs Q _ (Ab T i) true i3 x2
      let y := upd x2 (Ab T i) (true :: x2 (Ab T i))
      have s4 := irun1_jmp xs Q _ _ i4 y
      have hy1 : forall s, y s = x1 s := fun s => by
        show upd x2 (Ab T i) (true :: x2 (Ab T i)) s = x1 s
        cases e' : Nat.beq s (Ab T i) with
        | true =>
          rw [Found.Pnp1279.eq_of_beq s (Ab T i) e', upd_same]
          show true :: upd x1 (Ab T i) u (Ab T i) = _
          rw [upd_same, x1a, ha, hy]
        | false => rw [upd_other x2 (Ab T i) s _ e']; exact upd_other x1 (Ab T i) s u e'
      refine ⟨1 + (1 + (1 + 1)), Cfg.mk (adr w L e) y, le5 4 (Nat.le_succ 4),
        iruns_seq xs Q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs Q 1 _ _ _ _ _ _ _ s2' (iruns_seq xs Q 1 1 _ _ _ _ _ _ s3 s4)),
        ⟨rfl, fun r' hr' => (hy1 r').trans (x1lo r' hr'), fun r' hr' => by
          show Cnt m (c.regs r') (y (Ab T r')) (y (Be T r')); rw [hy1, hy1]; exact kc r' hr'⟩, ?_,
          fun i hi => (hy1 i).trans (x1h i hi)⟩
      show y T = cl
      rw [hy1]; exact x1c

end Found.Pnp1305

#print axioms Found.Pnp1305.nb_lt
#print axioms Found.Pnp1305.nb_gt
#print axioms Found.Pnp1305.lt_ab
#print axioms Found.Pnp1305.lt_be
#print axioms Found.Pnp1305.t_ab
#print axioms Found.Pnp1305.t_be
#print axioms Found.Pnp1305.ab_be
#print axioms Found.Pnp1305.hiR
#print axioms Found.Pnp1305.hiT
#print axioms Found.Pnp1305.hiA
#print axioms Found.Pnp1305.hiB
#print axioms Found.Pnp1305.beq_addR
#print axioms Found.Pnp1305.cnt_push_nil
#print axioms Found.Pnp1305.cnt_push_cons
#print axioms Found.Pnp1305.cnt_pop_nil
#print axioms Found.Pnp1305.cnt_pop_cons
#print axioms Found.Pnp1305.cnt_short
#print axioms Found.Pnp1305.cnt_long
#print axioms Found.Pnp1305.cnt_top
#print axioms Found.Pnp1305.cnt_be
#print axioms Found.Pnp1305.le5
#print axioms Found.Pnp1305.sstep

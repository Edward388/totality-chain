/-
  T330 piece 3450. found/Pnp3450 -- chain 3, step 18t-11h-20x(c5d-2b): the states of the tokenizer.
  After j bits the tokenizer state (q, c, o) has q <= 6, c <= j, at most j tokens, and every token (t, a) has
  t <= 6 and a <= j (Inv); one bit step keeps this with j + 1 (inv_step). A token has code at most TB M when its
  parts are at most M (code_tok), a token list of length K with such tokens has code at most K (2 TB M + 2) + 2
  (code_toks), and a state with parts at most M has code at most SB M K (code_st). So a state satisfying Inv j with
  j + 1 <= M has OkS V M o (Pnp3448) as soon as SB M (j + 1) <= V (okS_inv).
    * Inv, inv_step, TB, code_tok, code_toks, SB, code_st, SB_mono, okS_inv.
  CIC dependence: none.
-/
import found.Pnp3448
import lib.Semi
namespace Found.Pnp3450
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3025 (TokT)
open Found.Pnp3027 (St stB)
open Found.Pnp3029 (StT)
open Found.Pnp3448 (OkS)
open Found.Owf140 (enc_len)

/-- the invariant after j bits. -/
def Inv (j : Nat) (s : St) : Prop :=
  s.1 <= 6 /\ s.2.1 <= j /\ s.2.2.length <= j /\ forall p, List.Mem p s.2.2 -> p.1 <= 6 /\ p.2 <= j

theorem keep (j q c q' c' : Nat) (o : List (Nat × Nat)) (hq : q' <= 6) (hc : c' <= j + 1) (h : Inv j (q, c, o)) :
    Inv (j + 1) (q', c', o) :=
  ⟨hq, hc, Nat.le_succ_of_le h.2.2.1, fun p hp => ⟨(h.2.2.2 p hp).1, Nat.le_succ_of_le (h.2.2.2 p hp).2⟩⟩

theorem push (j q c q' t a : Nat) (o : List (Nat × Nat)) (hq : q' <= 6) (ht : t <= 6) (ha : a <= j + 1)
    (h : Inv j (q, c, o)) : Inv (j + 1) (q', 0, (t, a) :: o) := by
  refine ⟨hq, Nat.zero_le _, Nat.succ_le_succ h.2.2.1, fun p hp => ?_⟩
  cases hp with
  | head => exact ⟨ht, ha⟩
  | tail _ h' => exact ⟨(h.2.2.2 p h').1, Nat.le_succ_of_le (h.2.2.2 p h').2⟩

/-- **one bit step keeps the invariant.** -/
theorem inv_step (j : Nat) : forall (s : St) (b : Bool), Inv j s -> Inv (j + 1) (stB s b)
  | (0, c, o), false, h => keep j 0 c 1 c o (Nat.le_add_left 1 5) (Nat.le_succ_of_le h.2.1) h
  | (0, c, o), true, h => keep j 0 c 2 c o (Nat.le_add_left 2 4) (Nat.le_succ_of_le h.2.1) h
  | (1, c, o), false, h => keep j 1 c 4 0 o (Nat.le_add_left 4 2) (Nat.zero_le _) h
  | (1, c, o), true, h => push j 1 c 0 1 0 o (Nat.zero_le 6) (Nat.le_add_left 1 5) (Nat.zero_le _) h
  | (2, c, o), false, h => keep j 2 c 3 0 o (Nat.le_add_left 3 3) (Nat.zero_le _) h
  | (2, c, o), true, h => keep j 2 c 5 0 o (Nat.le_add_left 5 1) (Nat.zero_le _) h
  | (3, c, o), false, h => push j 3 c 6 2 0 o (Nat.le_refl 6) (Nat.le_add_left 2 4) (Nat.zero_le _) h
  | (3, c, o), true, h => push j 3 c 6 3 0 o (Nat.le_refl 6) (Nat.le_add_left 3 3) (Nat.zero_le _) h
  | (4, c, o), true, h => keep j 4 c 4 (c + 1) o (Nat.le_add_left 4 2) (Nat.succ_le_succ h.2.1) h
  | (4, c, o), false, h => push j 4 c 6 0 c o (Nat.le_refl 6) (Nat.zero_le 6) (Nat.le_succ_of_le h.2.1) h
  | (5, c, o), true, h => keep j 5 c 5 (c + 1) o (Nat.le_add_left 5 1) (Nat.succ_le_succ h.2.1) h
  | (5, c, o), false, h => push j 5 c 6 4 c o (Nat.le_refl 6) (Nat.le_add_left 4 2) (Nat.le_succ_of_le h.2.1) h
  | (6, c, o), false, h => push j 6 c 6 5 0 o (Nat.le_refl 6) (Nat.le_add_left 5 1) (Nat.zero_le _) h
  | (6, c, o), true, h => push j 6 c 0 6 0 o (Nat.zero_le 6) (Nat.le_refl 6) (Nat.zero_le _) h
  | (k + 7, c, o), _, h => keep j (k + 7) c (k + 7) c o h.1 (Nat.le_succ_of_le h.2.1) h

/-- the code bound of a token. -/
def TB (M : Nat) : Nat := (6 * M + 2) + (6 * M + 2) + 2 + (6 * M + 2)

theorem nl (M a : Nat) (h : a <= M) : (cV (vcN a)).length <= 6 * M + 2 := Found.Pnp2999.cvN_le a M h

theorem code_tok (M t a : Nat) (ht : t <= M) (ha : a <= M) : (cV (vc TokT (t, a))).length <= TB M := by
  show (enc (cV (vcN t)) (cV (vcN a))).length <= TB M
  rw [enc_len]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (nl M t ht) (nl M t ht)) 2) (nl M a ha)

theorem ar1 (x T Y r : Nat) (hx : x <= T) (hr : r <= Y + 2) : x + x + 2 + r <= Y + (2 * T + 2) + 2 := by
  have e : T + T + 2 + (Y + 2) = Y + (2 * T + 2) + 2 := by lib_nat
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hx hx) 2) hr) (Nat.le_of_eq e)

/-- **the code bound of a token list.** -/
theorem code_toks (M : Nat) : forall o : List (Nat × Nat), (forall p, List.Mem p o -> p.1 <= M /\ p.2 <= M) ->
    (cV (vc (.list TokT) o)).length <= o.length * (2 * TB M + 2) + 2
  | [], _ => Nat.le_trans (Nat.le_of_eq Found.Pnp2999.nil_len) (Nat.le_add_left 2 _)
  | p :: o, h => by
    show (enc (cV (vc TokT p)) (cV (vcL (vc TokT) o))).length <= (o.length + 1) * (2 * TB M + 2) + 2
    rw [enc_len, Nat.succ_mul]
    exact ar1 _ (TB M) _ _ (code_tok M p.1 p.2 (h p (.head _)).1 (h p (.head _)).2)
      (code_toks M o (fun p' h' => h p' (.tail _ h')))

/-- the code bound of a state. -/
def SB (M K : Nat) : Nat := (6 * M + 2) + (6 * M + 2) + 2 + ((6 * M + 2) + (6 * M + 2) + 2 + (K * (2 * TB M + 2) + 2))

theorem SB_mono (M K K' : Nat) (h : K <= K') : SB M K <= SB M K' :=
  Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 2) _) _

/-- **the code bound of a state.** -/
theorem code_st (M q c : Nat) (o : List (Nat × Nat)) (hq : q <= M) (hc : c <= M)
    (ho : forall p, List.Mem p o -> p.1 <= M /\ p.2 <= M) : (cV (vc StT (q, (c, o)))).length <= SB M o.length := by
  show (enc (cV (vcN q)) (enc (cV (vcN c)) (cV (vc (.list TokT) o)))).length <= SB M o.length
  rw [enc_len, enc_len]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (nl M q hq) (nl M q hq)) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (nl M c hc) (nl M c hc)) 2) (code_toks M o ho))

/-- **the states one step can reach from a state with the invariant are bounded.** -/
theorem okS_inv (V M j : Nat) (s : St) (h : Inv j s) (hj : j + 1 <= M) (h6 : 6 <= M) (hV : SB M (j + 1) <= V) :
    OkS V M s.2.2 := by
  have ho : forall p, List.Mem p s.2.2 -> p.1 <= M /\ p.2 <= M := fun p hp =>
    ⟨Nat.le_trans (h.2.2.2 p hp).1 h6, Nat.le_trans (Nat.le_succ_of_le (h.2.2.2 p hp).2) hj⟩
  intro q c hq hc
  refine ⟨Nat.le_trans (code_st M q c s.2.2 hq hc ho) (Nat.le_trans (SB_mono M _ _ (Nat.le_succ_of_le h.2.2.1)) hV),
    fun t a ht ha => ?_⟩
  have ho' : forall p, List.Mem p ((t, a) :: s.2.2) -> p.1 <= M /\ p.2 <= M := fun p hp => by
    cases hp with
    | head => exact ⟨ht, ha⟩
    | tail _ h' => exact ho p h'
  exact Nat.le_trans (code_st M q c _ hq hc ho') (Nat.le_trans (SB_mono M _ _ (Nat.succ_le_succ h.2.2.1)) hV)

end Found.Pnp3450

#print axioms Found.Pnp3450.keep
#print axioms Found.Pnp3450.push
#print axioms Found.Pnp3450.inv_step
#print axioms Found.Pnp3450.nl
#print axioms Found.Pnp3450.code_tok
#print axioms Found.Pnp3450.ar1
#print axioms Found.Pnp3450.code_toks
#print axioms Found.Pnp3450.SB_mono
#print axioms Found.Pnp3450.code_st
#print axioms Found.Pnp3450.okS_inv

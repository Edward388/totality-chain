/-
  T330 piece 2573. found/Pnp2573 -- W53 attack (d), step D6b: the whole XOR after the restriction.
  If every term of Ts is killed by a pair of rho or has at most d of its variables in the free list Fr (in
  particular when no live long term is left, cntL d rho Fr Ts = 0), the free list is distinct of length > d and
  avoids rho, and the base point x agrees with rho, then the cube derivative of the XOR of the subcube indicators
  along Fr vanishes at x (cd_restr, cd_none). A base point agreeing with a consistent rho exists (base, base_agree).
    * cd_restr, cd_none, look, base, look_some, look_none, base_agree.
  CIC dependence: none.
-/
import found.Pnp2572
namespace Found.Pnp2573
set_option autoImplicit false
open Found.Pnp2567 (Tm cntF)
open Found.Pnp2565 (cd ND xorL cd_false cd_congr cd_xor)
open Found.Pnp2568 (kc cntL)
open Found.Pnp2571 (Disj Cons)
open Found.Pnp2572 (ind cd_killed cd_short no_long cntL_zero)

theorem cd_restr (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) (hnd : ND Fr) (hl : d < Fr.length)
    (hd : Disj rho Fr) (x : Nat -> Bool) (hx : forall q, List.Mem q rho -> x q.1 = q.2) :
    forall Ts : List Tm, (forall T, List.Mem T Ts ->
      (exists q, List.Mem q rho /\ kc q.1 q.2 T = true) \/ cntF T.1 Fr ≤ d) ->
    cd Fr (xorL (Ts.map ind)) x = false
  | [], _ => cd_false Fr x
  | T :: Ts, h => by
    have e1 : cd Fr (xorL ((T :: Ts).map ind)) x = xor (cd Fr (ind T) x) (cd Fr (xorL (Ts.map ind)) x) := by
      rw [cd_congr (xorL ((T :: Ts).map ind)) (fun y => xor (ind T y) (xorL (Ts.map ind) y)) (fun _ => rfl) Fr x, cd_xor]
    have e2 : cd Fr (ind T) x = false := by
      cases h T (List.Mem.head _) with
      | inl hk =>
        obtain ⟨q, hq, hkq⟩ := hk
        exact cd_killed T q.1 q.2 hkq Fr x (hd q hq) (hx q hq)
      | inr hs => exact cd_short T Fr hnd (Nat.lt_of_le_of_lt hs hl) x
    rw [e1, e2, cd_restr d rho Fr hnd hl hd x hx Ts (fun T' hT' => h T' (List.Mem.tail _ hT'))]
    rfl

/-- **No live long term: the derivative of the XOR along the free list vanishes.** -/
theorem cd_none (d : Nat) (rho : List (Nat × Bool)) (Fr : List Nat) (hnd : ND Fr) (hl : d < Fr.length)
    (hd : Disj rho Fr) (x : Nat -> Bool) (hx : forall q, List.Mem q rho -> x q.1 = q.2) (Ts : List Tm)
    (h0 : cntL d rho Fr Ts = 0) : cd Fr (xorL (Ts.map ind)) x = false :=
  cd_restr d rho Fr hnd hl hd x hx Ts (fun T hT => no_long d rho Fr T (cntL_zero d rho Fr Ts h0 T hT))

def look (i : Nat) : List (Nat × Bool) -> Option Bool
  | [] => none
  | q :: rho => cond (Nat.beq q.1 i) (some q.2) (look i rho)

def base (rho : List (Nat × Bool)) (z : Nat -> Bool) (i : Nat) : Bool :=
  match look i rho with
  | some b => b
  | none => z i

theorem look_some (i : Nat) : forall (rho : List (Nat × Bool)) (b : Bool), look i rho = some b ->
    List.Mem (i, b) rho
  | [], _, h => nomatch h
  | q :: rho, b, h => by
    have h' : cond (Nat.beq q.1 i) (some q.2) (look i rho) = some b := h
    cases hb : Nat.beq q.1 i with
    | true =>
      rw [hb] at h'
      have e1 : q.1 = i := LibMod.beq_true hb
      have e2 : q.2 = b := Option.some.inj h'
      have e3 : q = (i, b) := by rw [<- e1, <- e2]
      rw [<- e3]; exact List.Mem.head _
    | false => rw [hb] at h'; exact List.Mem.tail _ (look_some i rho b h')

theorem look_none (i : Nat) : forall (rho : List (Nat × Bool)) (b : Bool), look i rho = none ->
    Not (List.Mem (i, b) rho)
  | [], _, _, h => nomatch h
  | q :: rho, b, h, hm => by
    have h' : cond (Nat.beq q.1 i) (some q.2) (look i rho) = none := h
    cases hm with
    | head =>
      rw [Found.Pnp2565.beq_self] at h'
      have h2 : some b = none := h'
      nomatch h2
    | tail _ hm' =>
      cases hb : Nat.beq q.1 i with
      | true =>
        rw [hb] at h'
        have h2 : some q.2 = none := h'
        nomatch h2
      | false => rw [hb] at h'; exact look_none i rho b h' hm'

/-- **A base point agreeing with a consistent restriction.** -/
theorem base_agree (rho : List (Nat × Bool)) (hc : Cons rho) (z : Nat -> Bool) :
    forall q, List.Mem q rho -> base rho z q.1 = q.2 := fun q hq => by
  show (match look q.1 rho with | some b => b | none => z q.1) = q.2
  cases hl : look q.1 rho with
  | some b => exact hc (q.1, b) q (look_some q.1 rho b hl) hq rfl
  | none => exact absurd hq (look_none q.1 rho q.2 hl)

end Found.Pnp2573

#print axioms Found.Pnp2573.cd_restr
#print axioms Found.Pnp2573.cd_none
#print axioms Found.Pnp2573.look_some
#print axioms Found.Pnp2573.look_none
#print axioms Found.Pnp2573.base_agree

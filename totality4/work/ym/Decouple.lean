/-
  ym/Decouple — T45, cycle 22 (ℤ₂, any dimension): exact decoupling of plaquette groups with disjoint link supports.

  s : List Bool marks a set of links. `off s n`: n vanishes on s; `on s m`: m vanishes off s.
    band4, evenAll_split           evenAll (n + m) = evenAll n ∧ evenAll m when n is off s and m is on s
    zadd_assoc, zadd_zl, on_zl, on_zadd, off_zadd, len_zadd'
    G_shift                          G (n + m) P₂ = [n even] · G m P₂   (P₂ on s, n off s)
    decouple                         G n (P₁ ++ P₂) = G n P₁ · G 0 P₂     (n, P₁ off s; P₂ on s)
  So with StrongZ2: if the plaquettes split into a part P₁ that shares no link with a part P₂, and the loop lies in
  the links of P₁ (off s), then ⟨W⟩ = G_W/G_0 is computed from P₁ alone — the decoupled part P₂ cancels exactly.
  This is the exact case of the connected-component factorisation S2c.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.StrongZ2

namespace Decouple

open YMChain LinkIntegral GKS StrongZ2

variable {R : Type} (K : DetChain.CRing R)

def off : List Bool → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => True
  | s :: ss, a :: n => (s = true → a = 0) ∧ off ss n

def on : List Bool → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => True
  | s :: ss, a :: n => (s = false → a = 0) ∧ on ss n

theorem band4 (a b c : Bool) : (a && (b && c)) = ((true && b) && (a && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem band4' (a b c : Bool) : (a && (b && c)) = ((a && b) && (true && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem evenAll_split : ∀ (s : List Bool) (n m : List Nat), s.length = n.length → n.length = m.length →
    off s n → on s m → evenAll (zadd n m) = (evenAll n && evenAll m)
  | [], [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _, _ => absurd h Nat.noConfusion
  | _ :: _, [], _, h, _, _, _ => absurd h Nat.noConfusion
  | _ :: _, _ :: _, [], _, h, _, _ => absurd h Nat.noConfusion
  | [], [], _ :: _, _, h, _, _ => absurd h Nat.noConfusion
  | b :: s, a :: n, c :: m, hs, hl, ho, hn => by
    show (parity (a + c) && evenAll (zadd n m)) = ((parity a && evenAll n) && (parity c && evenAll m))
    rw [evenAll_split s n m (Nat.succ.inj hs) (Nat.succ.inj hl) ho.2 hn.2]
    cases b with
    | true =>
      rw [ho.1 rfl, Nat.zero_add]
      exact band4 _ _ _
    | false =>
      rw [hn.1 rfl]
      exact band4' _ _ _

theorem zadd_assoc : ∀ n m q : List Nat, zadd (zadd n m) q = zadd n (zadd m q)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: n, b :: m, c :: q => by
    show (a + b + c) :: zadd (zadd n m) q = (a + (b + c)) :: zadd n (zadd m q)
    rw [Nat.add_assoc, zadd_assoc n m q]

theorem zadd_zl : ∀ n : List Nat, zadd n (zl n.length) = n
  | [] => rfl
  | a :: n => by
    show (a + 0) :: zadd n (zl n.length) = a :: n
    rw [zadd_zl n]
    rfl

theorem on_zl : ∀ (s : List Bool) (L : Nat), on s (zl L)
  | [], _ => trivial
  | _ :: _, 0 => trivial
  | _ :: s, L + 1 => ⟨fun _ => rfl, on_zl s L⟩

theorem on_zadd : ∀ (s : List Bool) (m q : List Nat), on s m → on s q → on s (zadd m q)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, hq => hq
  | _ :: _, _ :: _, [], hm, _ => hm
  | b :: s, a :: m, c :: q, hm, hq => ⟨fun hb => by rw [hm.1 hb, hq.1 hb], on_zadd s m q hm.2 hq.2⟩

theorem off_zadd : ∀ (s : List Bool) (m q : List Nat), off s m → off s q → off s (zadd m q)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, hq => hq
  | _ :: _, _ :: _, [], hm, _ => hm
  | b :: s, a :: m, c :: q, hm, hq => ⟨fun hb => by rw [hm.1 hb, hq.1 hb], off_zadd s m q hm.2 hq.2⟩

theorem len_zadd' : ∀ n m : List Nat, n.length = m.length → (zadd n m).length = n.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Nat.noConfusion
  | _ :: _, [], h => absurd h Nat.noConfusion
  | _ :: n, _ :: m, h => congrArg Nat.succ (len_zadd' n m (Nat.succ.inj h))

/-- **Shift by a decoupled part**: `G (n + m) P₂ = [n even] · G m P₂`. -/
theorem G_shift (t : R) (s : List Bool) (n : List Nat) (hs : s.length = n.length) (hn : off s n) :
    ∀ (P2 : List (List Nat)) (m : List Nat), m.length = n.length → on s m →
      (∀ q, memL q P2 → q.length = n.length ∧ on s q) →
      G K t (zadd n m) P2 = (if evenAll n = true then G K t m P2 else K.zero)
  | [], m, hm, hon, _ => by
    show (if evenAll (zadd n m) = true then K.one else K.zero)
      = (if evenAll n = true then (if evenAll m = true then K.one else K.zero) else K.zero)
    rw [evenAll_split s n m hs hm.symm hn hon]
    cases evenAll n <;> cases evenAll m <;> rfl
  | q :: P2, m, hm, hon, hP => by
    have hq := hP q (Or.inl rfl)
    have hmq : (zadd m q).length = n.length := (len_zadd' m q (hm.trans hq.1.symm)).trans hm
    show K.add (G K t (zadd n m) P2) (K.mul t (G K t (zadd (zadd n m) q) P2))
      = (if evenAll n = true then K.add (G K t m P2) (K.mul t (G K t (zadd m q) P2)) else K.zero)
    rw [zadd_assoc, G_shift t s n hs hn P2 m hm hon (fun r hr => hP r (Or.inr hr)),
      G_shift t s n hs hn P2 (zadd m q) hmq (on_zadd s m q hon hq.2) (fun r hr => hP r (Or.inr hr))]
    cases evenAll n with
    | true => rfl
    | false => show K.add K.zero (K.mul t K.zero) = K.zero; rw [DetChain.mul_zero, K.zero_add]

/-- **Exact decoupling**: `G n (P₁ ++ P₂) = G n P₁ · G 0 P₂` when the loop and `P₁` avoid the links of `P₂`. -/
theorem decouple (t : R) (s : List Bool) (P2 : List (List Nat)) :
    ∀ (P1 : List (List Nat)) (n : List Nat), s.length = n.length → off s n →
      (∀ q, memL q P1 → q.length = n.length ∧ off s q) →
      (∀ q, memL q P2 → q.length = n.length ∧ on s q) →
      G K t n (P1 ++ P2) = K.mul (G K t n P1) (G K t (zl n.length) P2)
  | [], n, hs, hn, _, hP2 => by
    show G K t n P2 = K.mul (if evenAll n = true then K.one else K.zero) (G K t (zl n.length) P2)
    have := G_shift K t s n hs hn P2 (zl n.length) (len_zl n.length) (on_zl s n.length) hP2
    rw [zadd_zl] at this
    rw [this]
    cases evenAll n with
    | true => exact (K.one_mul _).symm
    | false => exact (DetChain.zero_mul' K _).symm
  | q :: P1, n, hs, hn, hP1, hP2 => by
    have hq := hP1 q (Or.inl rfl)
    have hl : (zadd n q).length = n.length := len_zadd' n q hq.1.symm
    show K.add (G K t n (P1 ++ P2)) (K.mul t (G K t (zadd n q) (P1 ++ P2)))
      = K.mul (K.add (G K t n P1) (K.mul t (G K t (zadd n q) P1))) (G K t (zl n.length) P2)
    rw [decouple t s P2 P1 n hs hn (fun r hr => hP1 r (Or.inr hr)) hP2]
    have ih := decouple t s P2 P1 (zadd n q) (hs.trans hl.symm) (off_zadd s n q hn hq.2)
      (fun r hr => ⟨(hP1 r (Or.inr hr)).1.trans hl.symm, (hP1 r (Or.inr hr)).2⟩)
      (fun r hr => ⟨(hP2 r hr).1.trans hl.symm, (hP2 r hr).2⟩)
    rw [hl] at ih
    rw [ih, DetChain.right_distrib, K.mul_assoc]

end Decouple

#print axioms Decouple.band4
#print axioms Decouple.band4'
#print axioms Decouple.evenAll_split
#print axioms Decouple.zadd_assoc
#print axioms Decouple.zadd_zl
#print axioms Decouple.on_zl
#print axioms Decouple.on_zadd
#print axioms Decouple.off_zadd
#print axioms Decouple.len_zadd'
#print axioms Decouple.G_shift
#print axioms Decouple.decouple

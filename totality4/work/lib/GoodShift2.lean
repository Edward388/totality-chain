/-
  lib/GoodShift2.lean — T46 shared library: a common good point for two nonzero polynomials (agent1 Trager Tr17:
  a shift c with leading coefficient and discriminant both nonzero), among |p| + |q| distinct candidates.
    search2        (∃ x ∈ l, p(x) ≠ 0 ∧ q(x) ≠ 0) ∨ (∀ x ∈ l, p(x) = 0 ∨ q(x) = 0)
    split_roots    if every x ∈ l kills p or q, l splits into distinct roots of p and distinct roots of q
    good_pick2     no zero divisors, Dist l, |p| + |q| ≤ |l| + 1, p, q not all zero ⇒ ∃ x ∈ l, p(x) ≠ 0 ∧ q(x) ≠ 0
    good_nat2      ∃ k < |p| + |q|, p(castN k) ≠ 0 ∧ q(castN k) ≠ 0   (characteristic 0)
    good_int2      the same over Int without hypotheses
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GoodShift

namespace LibGoodShift2
open DetChain LibRing LibPoly LibGoodShift

variable {R : Type} (K : CRing R)

theorem search2 (dec : ∀ a : R, a = K.zero ∨ ¬ a = K.zero) (p q : List R) : ∀ l : List R,
    (Exists fun x => x ∈ l ∧ ¬ ev K p x = K.zero ∧ ¬ ev K q x = K.zero) ∨ (∀ x, x ∈ l → ev K p x = K.zero ∨ ev K q x = K.zero)
  | [] => Or.inr (fun _ h => nomatch h)
  | a :: l =>
    match search2 dec p q l with
    | Or.inl ⟨x, hx, h1, h2⟩ => Or.inl ⟨x, List.Mem.tail a hx, h1, h2⟩
    | Or.inr hall =>
      match dec (ev K p a), dec (ev K q a) with
      | Or.inr h1, Or.inr h2 => Or.inl ⟨a, List.Mem.head l, h1, h2⟩
      | Or.inl h1, _ => Or.inr (fun x hx => match mem_cons hx with
        | Or.inl e => e ▸ Or.inl h1
        | Or.inr hx' => hall x hx')
      | _, Or.inl h2 => Or.inr (fun x hx => match mem_cons hx with
        | Or.inl e => e ▸ Or.inr h2
        | Or.inr hx' => hall x hx')

/-- **Split a list of common-vanishing points into roots of p and roots of q.** -/
theorem split_roots (p q : List R) : ∀ l : List R, Dist l → (∀ x, x ∈ l → ev K p x = K.zero ∨ ev K q x = K.zero) →
    Exists fun lp : List R => Exists fun lq : List R => Dist lp ∧ Dist lq ∧ (∀ x, x ∈ lp → ev K p x = K.zero) ∧
      (∀ x, x ∈ lq → ev K q x = K.zero) ∧ (∀ x, x ∈ lp → x ∈ l) ∧ (∀ x, x ∈ lq → x ∈ l) ∧ lp.length + lq.length = l.length
  | [], _, _ =>
    have e0 : ∀ x : R, x ∈ ([] : List R) → False := fun _ h => nomatch h
    ⟨[], [], ⟨trivial, ⟨trivial, ⟨fun x h => absurd h (e0 x), ⟨fun x h => absurd h (e0 x), ⟨fun x h => absurd h (e0 x),
      ⟨fun x h => absurd h (e0 x), rfl⟩⟩⟩⟩⟩⟩⟩
  | a :: l, hd, hr =>
    match split_roots p q l hd.2 (fun x hx => hr x (List.Mem.tail a hx)) with
    | ⟨lp, lq, dp, dq, rp, rq, sp, sq, hlen⟩ =>
      match hr a (List.Mem.head l) with
      | Or.inl ha => ⟨a :: lp, lq, ⟨fun b hb e => hd.1 b (sp b hb) e, dp⟩, dq,
          fun x hx => match mem_cons hx with
            | Or.inl e => e ▸ ha
            | Or.inr hx' => rp x hx',
          rq,
          fun x hx => match mem_cons hx with
            | Or.inl e => e ▸ List.Mem.head l
            | Or.inr hx' => List.Mem.tail a (sp x hx'),
          fun x hx => List.Mem.tail a (sq x hx),
          by show lp.length + 1 + lq.length = l.length + 1; rw [← hlen]; exact Nat.succ_add lp.length lq.length⟩
      | Or.inr ha => ⟨lp, a :: lq, dp, ⟨fun b hb e => hd.1 b (sq b hb) e, dq⟩, rp,
          fun x hx => match mem_cons hx with
            | Or.inl e => e ▸ ha
            | Or.inr hx' => rq x hx',
          fun x hx => List.Mem.tail a (sp x hx),
          fun x hx => match mem_cons hx with
            | Or.inl e => e ▸ List.Mem.head l
            | Or.inr hx' => List.Mem.tail a (sq x hx'),
          by show lp.length + (lq.length + 1) = l.length + 1; rw [← hlen]; rfl⟩

/-- **A common good point among |p| + |q| − 1 distinct points.** -/
theorem good_pick2 (hK : NoZD K) (dec : ∀ a : R, a = K.zero ∨ ¬ a = K.zero) (l p q : List R) (hd : Dist l)
    (hl : p.length + q.length ≤ l.length + 1) (hp : ¬ AllZ K p) (hq : ¬ AllZ K q) :
    Exists fun x => x ∈ l ∧ ¬ ev K p x = K.zero ∧ ¬ ev K q x = K.zero :=
  match search2 K dec p q l with
  | Or.inl h => h
  | Or.inr hall =>
    match split_roots K p q l hd hall with
    | ⟨lp, lq, dp, dq, rp, rq, _, _, hlen⟩ =>
      have h1 := roots_lt K hK p lp hp dp rp
      have h2 := roots_lt K hK q lq hq dq rq
      have h3 : lp.length + lq.length + 2 ≤ p.length + q.length :=
        Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add h1 h2)
      have h4 : lp.length + lq.length + 2 ≤ lp.length + lq.length + 1 := Nat.le_trans h3 (by rw [hlen]; exact hl)
      absurd h4 (Nat.not_succ_le_self _)

/-- **Characteristic 0: a common good integer shift k < |p| + |q|.** -/
theorem good_nat2 (hK : NoZD K) (dec : ∀ a : R, a = K.zero ∨ ¬ a = K.zero) (hinj : ∀ i j, castN K i = castN K j → i = j)
    (p q : List R) (hp : ¬ AllZ K p) (hq : ¬ AllZ K q) :
    Exists fun k => k < p.length + q.length ∧ ¬ ev K p (castN K k) = K.zero ∧ ¬ ev K q (castN K k) = K.zero :=
  match good_pick2 K hK dec (natList K (p.length + q.length)) p q (dist_natList K hinj _)
      (Nat.le_trans (Nat.le_of_eq (len_natList K _).symm) (Nat.le_succ _)) hp hq with
  | ⟨x, hx, h1, h2⟩ => match mem_natList K _ x hx with
    | ⟨k, hk, e⟩ => ⟨k, hk, e ▸ h1, e ▸ h2⟩

/-- **Over Int.** -/
theorem good_int2 (p q : List Int) (hp : ¬ AllZ LibInt.intR p) (hq : ¬ AllZ LibInt.intR q) :
    Exists fun k : Nat => k < p.length + q.length ∧ ¬ ev LibInt.intR p (Int.ofNat k) = 0 ∧ ¬ ev LibInt.intR q (Int.ofNat k) = 0 :=
  match good_nat2 LibInt.intR LibInt.int_noZD int_dec
      (fun i j e => Int.ofNat.inj ((castN_int i).symm.trans (e.trans (castN_int j)))) p q hp hq with
  | ⟨k, hk, h1, h2⟩ => ⟨k, hk, by rw [← castN_int]; exact h1, by rw [← castN_int]; exact h2⟩

end LibGoodShift2

#print axioms LibGoodShift2.search2
#print axioms LibGoodShift2.split_roots
#print axioms LibGoodShift2.good_pick2
#print axioms LibGoodShift2.good_nat2
#print axioms LibGoodShift2.good_int2

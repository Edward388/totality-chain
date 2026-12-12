/-
  ym/Factor — T45, cycle 30 (Lad1, ℤ₂, any dimension): the connected-component factorisation S2c.

  Loop n (link multiplicities), plaquettes P (link-incidence vectors), t = tanh β ≥ 0, masks of length N = |P|.
    touch p q        p and q share a link (both nonzero somewhere)
    V n P A          A ∪ {plaquettes touching the loop or a plaquette of A}; cl = Closure.cl (V n P) N
                     cl S = the part of S connected to the loop
    term_split       if the C-part and the B-part of a mask share no link with each other, and the B-part shares none
                     with the loop: term (n + m) (C ∪ B) = term n C · term m B
    fix_read         a plaquette of S \ cl S touches neither the loop nor cl S       (from Closure.cl_fix)
    factor           **G_W ≤ C_W · G_0**,  C_W = Σ_{A = cl A} t^|A| [∂A = W]
  Since ⟨W⟩ = G_W / G_0 (StrongZ2.N_eq), this is ⟨W⟩ ≤ C_W: the Wilson loop is bounded by a sum over plaquette sets
  every component of which is connected to the loop — closed surfaces far away have cancelled. C_W only grows with
  the lattice and is bounded by counting connected sets (next: Lad1 counting, C_W ≤ Σ_{k ≥ Area} c^k t^k).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.MaskSum
import ym.Closure
import ym.AreaLower

namespace Factor

open YMChain LinkIntegral GKS StrongZ2 MaskSum Closure

variable {R : Type} (K : DetChain.CRing R)

def nzb : Nat → Bool
  | 0 => false
  | _ + 1 => true

def touch : List Nat → List Nat → Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: x, b :: y => (nzb a && nzb b) || touch x y

def anyT : List (List Nat) → List Bool → List Nat → Bool
  | [], _, _ => false
  | _ :: _, [], _ => false
  | p :: P, a :: A, q => (a && touch q p) || anyT P A q

def vAux (r : List Nat → Bool) : List (List Nat) → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | q :: P, a :: A => (a || r q) :: vAux r P A

def V (n : List Nat) (P : List (List Nat)) (A : List Bool) : List Bool :=
  vAux (fun q => touch q n || anyT P A q) P A

def notB : List Bool → List Bool
  | [] => []
  | a :: x => (!a) :: notB x

def selL : List (List Nat) → List Bool → List (List Nat)
  | [], _ => []
  | _ :: _, [] => []
  | q :: P, true :: A => q :: selL P A
  | _ :: P, false :: A => selL P A

def disjN : List Nat → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => True
  | a :: x, b :: y => (a = 0 ∨ b = 0) ∧ disjN x y

def disjM : List Bool → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => True
  | a :: x, b :: y => ¬(a = true ∧ b = true) ∧ disjM x y

theorem vAux_ge (r : List Nat → Bool) : ∀ (P : List (List Nat)) (A : List Bool), P.length = A.length →
    leB A (vAux r P A)
  | [], [], _ => trivial
  | [], _ :: _, h => absurd h Nat.noConfusion
  | _ :: _, [], h => absurd h Nat.noConfusion
  | _ :: P, _ :: A, h => ⟨fun e => by rw [e]; rfl, vAux_ge r P A (Nat.succ.inj h)⟩

theorem touch_disj : ∀ p q : List Nat, touch p q = false → disjN p q
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | 0 :: x, _ :: y, h => ⟨Or.inl rfl, touch_disj x y h⟩
  | (_ + 1) :: x, 0 :: y, h => ⟨Or.inr rfl, touch_disj x y h⟩
  | (_ + 1) :: _, (_ + 1) :: _, h => absurd h Bool.noConfusion

theorem disj_comm : ∀ p q : List Nat, disjN p q → disjN q p
  | [], [], _ => trivial
  | [], _ :: _, _ => trivial
  | _ :: _, [], _ => trivial
  | _ :: x, _ :: y, h => ⟨h.1.symm, disj_comm x y h.2⟩

theorem disj_zadd_left : ∀ n q m : List Nat, disjN n m → disjN q m → disjN (zadd n q) m
  | [], _, _, _, h => h
  | _ :: _, [], _, h, _ => h
  | _ :: _, _ :: _, [], _, _ => trivial
  | a :: n, b :: q, c :: m, h1, h2 => by
    refine ⟨?_, disj_zadd_left n q m h1.2 h2.2⟩
    cases h1.1 with
    | inr hc => exact Or.inr hc
    | inl ha =>
      cases h2.1 with
      | inr hc => exact Or.inr hc
      | inl hb => exact Or.inl (by rw [ha, hb])

theorem disj_zadd_right (n m q : List Nat) (h1 : disjN n m) (h2 : disjN n q) : disjN n (zadd m q) :=
  disj_comm _ _ (disj_zadd_left m q n (disj_comm _ _ h1) (disj_comm _ _ h2))

theorem disj_zl : ∀ (x : List Nat) (k : Nat), disjN x (zl k)
  | [], _ => trivial
  | _ :: _, 0 => trivial
  | _ :: x, k + 1 => ⟨Or.inr rfl, disj_zl x k⟩

theorem band3 (a b c : Bool) : (a && (b && c)) = ((true && b) && (a && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem even_split : ∀ n m : List Nat, disjN n m → evenAll (zadd n m) = (evenAll n && evenAll m)
  | [], _, _ => rfl
  | _ :: _, [], _ => (Bool.and_true _).symm
  | a :: n, b :: m, h => by
    show (parity (a + b) && evenAll (zadd n m)) = ((parity a && evenAll n) && (parity b && evenAll m))
    rw [even_split n m h.2]
    cases h.1 with
    | inl ha => rw [ha, Nat.zero_add]; exact band3 _ _ _
    | inr hb => rw [hb]; exact Decouple.band4' _ _ _

/-- **Splitting a mask into two link-disjoint parts.** -/
theorem term_split (t : R) : ∀ (P : List (List Nat)) (C B : List Bool) (n m : List Nat),
    C.length = P.length → B.length = P.length → disjM C B → disjN n m →
    (∀ q, memL q (selL P C) → disjN q m) → (∀ q, memL q (selL P B) → disjN n q) →
    (∀ q q', memL q (selL P C) → memL q' (selL P B) → disjN q q') →
    MaskSum.term K t (zadd n m) P (orB C B) = K.mul (MaskSum.term K t n P C) (MaskSum.term K t m P B)
  | [], _, _, n, m, _, _, _, hnm, _, _, _ => by
    show (if evenAll (zadd n m) = true then K.one else K.zero)
      = K.mul (if evenAll n = true then K.one else K.zero) (if evenAll m = true then K.one else K.zero)
    rw [even_split n m hnm]
    cases evenAll n <;> cases evenAll m
    · exact (DetChain.zero_mul' K _).symm
    · exact (DetChain.zero_mul' K _).symm
    · exact (DetChain.mul_zero K _).symm
    · exact (K.one_mul _).symm
  | _ :: _, [], _, _, _, h, _, _, _, _, _, _ => absurd h Nat.noConfusion
  | _ :: _, _ :: _, [], _, _, _, h, _, _, _, _, _ => absurd h Nat.noConfusion
  | q :: P, c :: C, b :: B, n, m, hC, hB, hd, hnm, hCm, hnB, hCB => by
    have hC' := Nat.succ.inj hC
    have hB' := Nat.succ.inj hB
    cases c with
    | false =>
      cases b with
      | false =>
        exact term_split t P C B n m hC' hB' hd.2 hnm hCm hnB hCB
      | true =>
        -- the B part takes q
        show K.mul t (MaskSum.term K t (zadd (zadd n m) q) P (orB C B))
          = K.mul (MaskSum.term K t n P C) (K.mul t (MaskSum.term K t (zadd m q) P B))
        have hq : disjN n q := hnB q (Or.inl rfl)
        rw [Decouple.zadd_assoc,
          term_split t P C B n (zadd m q) hC' hB' hd.2 (disj_zadd_right n m q hnm hq)
            (fun r hr => disj_zadd_right r m q (hCm r hr) (hCB r q hr (Or.inl rfl)))
            (fun r hr => hnB r (Or.inr hr)) (fun r r' hr hr' => hCB r r' hr (Or.inr hr')),
          ← K.mul_assoc, K.mul_comm t, K.mul_assoc]
    | true =>
      cases b with
      | true => exact absurd ⟨rfl, rfl⟩ hd.1
      | false =>
        show K.mul t (MaskSum.term K t (zadd (zadd n m) q) P (orB C B))
          = K.mul (K.mul t (MaskSum.term K t (zadd n q) P C)) (MaskSum.term K t m P B)
        have hq : disjN q m := hCm q (Or.inl rfl)
        rw [Decouple.zadd_assoc, AreaLower.zadd_comm m q, ← Decouple.zadd_assoc,
          term_split t P C B (zadd n q) m hC' hB' hd.2 (disj_zadd_left n q m hnm hq)
            (fun r hr => hCm r (Or.inr hr))
            (fun r hr => disj_zadd_left n q r (hnB r hr) (hCB q r (Or.inl rfl) hr))
            (fun r r' hr hr' => hCB r r' (Or.inr hr) hr'),
          K.mul_assoc]

/-- **Reading the fixpoint.** -/
theorem fix_read (r : List Nat → Bool) : ∀ (P : List (List Nat)) (S C : List Bool),
    S.length = P.length → C.length = P.length → andB S (vAux r P C) = C →
    ∀ q, memL q (selL P (andB S (notB C))) → r q = false
  | [], _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, h, _, _, _, _ => absurd h Nat.noConfusion
  | _ :: _, _ :: _, [], _, h, _, _, _ => absurd h Nat.noConfusion
  | p :: P, s :: S, c :: C, hS, hC, hfix, q, hq => by
    have hhead : (s && (c || r p)) = c := List.head_eq_of_cons_eq hfix
    have htail : andB S (vAux r P C) = C := List.tail_eq_of_cons_eq hfix
    have ih := fix_read r P S C (Nat.succ.inj hS) (Nat.succ.inj hC) htail q
    cases s with
    | false => exact ih hq
    | true =>
      cases c with
      | true => exact ih hq
      | false =>
        cases hq with
        | inl e => rw [e]; exact hhead
        | inr hq => exact ih hq

theorem anyT_sel : ∀ (P : List (List Nat)) (C : List Bool) (q' : List Nat), anyT P C q' = false →
    ∀ q, memL q (selL P C) → touch q' q = false
  | [], _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, h => h.elim
  | p :: P, false :: C, q', h, q, hq => anyT_sel P C q' h q hq
  | p :: P, true :: C, q', h, q, hq => by
    have h' : (touch q' p || anyT P C q') = false := h
    cases e : touch q' p with
    | true => rw [e] at h'; exact absurd h' Bool.noConfusion
    | false =>
      rw [e] at h'
      cases hq with
      | inl hq => rw [hq]; exact e
      | inr hq => exact anyT_sel P C q' h' q hq

theorem split_mask : ∀ C S : List Bool, leB C S →
    S = orB C (andB S (notB C)) ∧ disjM C (andB S (notB C)) ∧ (andB S (notB C)).length = S.length
  | [], [], _ => ⟨rfl, trivial, rfl⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | c :: C, s :: S, h => by
    have ih := split_mask C S h.2
    refine ⟨?_, ⟨?_, ih.2.1⟩, congrArg Nat.succ ih.2.2⟩
    · show s :: S = (c || (s && !c)) :: orB C (andB S (notB C))
      rw [← ih.1]
      have k : c = true → s = true := h.1
      cases c <;> cases s <;> first | rfl | exact absurd (k rfl) Bool.noConfusion
    · intro e
      have e1 := e.1
      have e2 : (s && !c) = true := e.2
      rw [e1] at e2
      cases s <;> exact absurd e2 Bool.noConfusion

variable (O : ORing K)

theorem term_nn (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) :
    ∀ (P : List (List Nat)) (n : List Nat) (S : List Bool), O.le K.zero (MaskSum.term K t n P S)
  | [], n, _ => by
    show O.le K.zero (if evenAll n = true then K.one else K.zero)
    cases evenAll n
    · exact O.le_refl _
    · exact h1
  | _ :: _, _, [] => O.le_refl _
  | q :: P, n, true :: S => O.mul_nonneg _ _ ht (term_nn h1 t ht P (zadd n q) S)
  | _ :: P, n, false :: S => term_nn h1 t ht P n S

/-- The connected surface sum `C_W = Σ_{A = cl A} t^|A| [∂A = W]`. -/
def CW (t : R) (n : List Nat) (P : List (List Nat)) : R :=
  sumK K (fun A => if Closure.cl (V n P) P.length A = A then MaskSum.term K t n P A else K.zero) (bools P.length)

/-- **Connected-component factorisation**: `G_W ≤ C_W · G_0`. -/
theorem factor (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (n : List Nat) (P : List (List Nat)) :
    O.le (G K t n P) (K.mul (CW K t n P) (G K t (zl n.length) P)) := by
  let N := P.length
  have hV : ∀ A : List Bool, A.length = N → leB A (V n P A) := fun A hA => vAux_ge _ P A hA.symm
  let c : List Bool → List Bool := Closure.cl (V n P) N
  let d : List Bool → List Bool := fun S => andB S (notB (c S))
  let g : List Bool → R := fun A => if c A = A then MaskSum.term K t n P A else K.zero
  let h : List Bool → R := MaskSum.term K t (zl n.length) P
  have hc : ∀ S, S.length = N → (c S).length = N := fun S hS => cl_len (V n P) N hV S hS
  have hsplit : ∀ S, S.length = N →
      S = orB (c S) (d S) ∧ disjM (c S) (d S) ∧ (d S).length = S.length :=
    fun S hS => split_mask (c S) S (cl_le (V n P) N hV S hS)
  have hd : ∀ S, S.length = N → (d S).length = N := fun S hS => (hsplit S hS).2.2.trans hS
  have hterm : ∀ S, S.length = N → MaskSum.term K t n P S = K.mul (g (c S)) (h (d S)) := by
    intro S hS
    have hfix : andB S (vAux (fun q => touch q n || anyT P (c S) q) P (c S)) = c S := cl_fix (V n P) N hV S hS
    have hread := fix_read _ P S (c S) hS (hc S hS) hfix
    have hB : ∀ q, memL q (selL P (d S)) → touch q n = false ∧ anyT P (c S) q = false := by
      intro q hq
      have e : (touch q n || anyT P (c S) q) = false := hread q hq
      cases e1 : touch q n with
      | true => rw [e1] at e; exact absurd e Bool.noConfusion
      | false => rw [e1] at e; exact ⟨rfl, e⟩
    have hgc : g (c S) = MaskSum.term K t n P (c S) := ip (cl_idem (V n P) N hV S hS)
    rw [hgc]
    have hS' := (hsplit S hS).1
    have e := term_split K t P (c S) (d S) n (zl n.length) (hc S hS) (hd S hS) (hsplit S hS).2.1
      (disj_zl n _) (fun q _ => disj_zl q _)
      (fun q hq => disj_comm _ _ (touch_disj _ _ (hB q hq).1))
      (fun q q' hq hq' => disj_comm _ _ (touch_disj _ _ (anyT_sel P (c S) q' (hB q' hq').2 q hq)))
    rw [Decouple.zadd_zl, ← hS'] at e
    exact e
  rw [MaskSum.G_mask K t P n, MaskSum.G_mask K t P (zl n.length),
    sumK_ext_mem K _ _ (bools N) (fun S hS => hterm S (ChangeVar2D.mem_bools_len N S hS))]
  exact inj_bound K O N c d g h hc hd (fun S hS => (hsplit S hS).1)
    (fun A => by
      show O.le K.zero (if c A = A then MaskSum.term K t n P A else K.zero)
      by_cases e : c A = A
      · rw [ip e]; exact term_nn K O h1 t ht P n A
      · rw [ineg e]; exact O.le_refl _)
    (fun B => term_nn K O h1 t ht P (zl n.length) B)

end Factor

#print axioms Factor.touch_disj
#print axioms Factor.disj_zadd_left
#print axioms Factor.even_split
#print axioms Factor.term_split
#print axioms Factor.fix_read
#print axioms Factor.anyT_sel
#print axioms Factor.split_mask
#print axioms Factor.term_nn
#print axioms Factor.factor

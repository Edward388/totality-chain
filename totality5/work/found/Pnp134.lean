/-
  T330 piece 134. found/Pnp134 -- k-evaluations and the rules of the Tait calculus (proof
  complexity ladder, step 3: bounded-depth Frege; Urquhart--Fu form for sequents).

  T assigns to each formula a set of partial matchings (its true branches). For a formula A:
    E1:    every element of T A is a matching of size <= k;
    KC:    every element of T (dual A) is a matching of size <= k incompatible with all of T A;
    KComp: every matching pi with |pi| + k <= |Hl| is compatible with an element of T A or
           of T (dual A);
  and for a disjunction orL l:
    E3:    every element of T (orL l) contains an element of T B for some B in l;
    E4:    every element of T (dual (orL l)) is incompatible with all of T B for B in l.
  A sequent G is true (Tr) when T (dual (orL G)) is empty. With 4k <= |Hl| every rule keeps
  truth (Ok collects the conditions used at each node; andL [] needs the empty branch), and the
  empty sequent is not true when T (andL []) contains the empty matching, so
  a derivation all of whose initial sequents are true and whose nodes are Ok is not a
  refutation. Proved: dual_dual, wit, tr_of_ok, false_not_tr, no_refutation.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp133

namespace Found.Pnp134

open Found.Pnp115 (mem_cons_cases)
open Found.Pnp116 (mem_app mem_app_l mem_app_r len_app)
open Found.Pnp132 (Fm dual dualL not_not TD)
open Found.Pnp133 (Compat Mt compat_symm compat_mono compat_app compat_app_r mt_app)

mutual
theorem dual_dual : forall f : Fm, dual (dual f) = f
  | .lit v b => by
    show Fm.lit v (!(!b)) = Fm.lit v b
    rw [not_not]
  | .orL l => by
    show Fm.orL (dualL (dualL l)) = Fm.orL l
    rw [dualL_dual l]
  | .andL l => by
    show Fm.andL (dualL (dualL l)) = Fm.andL l
    rw [dualL_dual l]
theorem dualL_dual : forall l : List Fm, dualL (dualL l) = l
  | [] => rfl
  | f :: l => by
    show dual (dual f) :: dualL (dualL l) = f :: l
    rw [dual_dual f, dualL_dual l]
end

def Sub (s t : List (Nat × Nat)) : Prop := forall p, p ∈ s -> p ∈ t

section
variable (Pg Hl : List Nat) (k : Nat) (T : Fm -> List (Nat × Nat) -> Prop)

def E1 (A : Fm) : Prop := forall s, T A s -> Mt Pg Hl s /\ s.length <= k
def KC (A : Fm) : Prop := forall s, T (dual A) s -> Mt Pg Hl s /\ s.length <= k /\ forall t, T A t -> Not (Compat s t)
def KComp (A : Fm) : Prop := forall p, Mt Pg Hl p -> p.length + k <= Hl.length ->
  Exists fun s => (T A s \/ T (dual A) s) /\ Compat s p
def E3 (l : List Fm) : Prop := forall s, T (Fm.orL l) s -> Exists fun B => B ∈ l /\ Exists fun t => T B t /\ Sub t s
def E4 (l : List Fm) : Prop := forall r, T (dual (Fm.orL l)) r -> forall B, B ∈ l -> forall t, T B t -> Not (Compat r t)
def Tr (G : List Fm) : Prop := forall r, T (dual (Fm.orL G)) r -> False
def LineOk (G : List Fm) : Prop := KC Pg Hl k T (Fm.orL G) /\ KComp Pg Hl k T (Fm.orL G) /\ E3 T G /\ E4 T G

/-- A true line has, for every small matching, a formula with a compatible true branch. -/
theorem wit (G : List Fm) (hL : LineOk Pg Hl k T G) (ht : Tr T G) (p : List (Nat × Nat)) (hp : Mt Pg Hl p)
    (hl : p.length + k <= Hl.length) : Exists fun B => B ∈ G /\ Exists fun t => T B t /\ Compat t p := by
  cases hL.2.1 p hp hl with
  | intro s hs =>
    cases hs.1 with
    | inr d => exact absurd d (ht s)
    | inl a =>
      cases hL.2.2.1 s a with
      | intro B hB =>
        cases hB.2 with
        | intro t ht' => exact Exists.intro B (And.intro hB.1 (Exists.intro t (And.intro ht'.1
            (compat_mono s p t p hs.2 ht'.2 (fun q hq => hq)))))

end

theorem sub_l (s t : List (Nat × Nat)) : Sub s (s ++ t) := fun p hp => mem_app_l p t s hp
theorem sub_r (s t : List (Nat × Nat)) : Sub t (s ++ t) := fun p hp => mem_app_r p t s hp
theorem sub_refl (s : List (Nat × Nat)) : Sub s s := fun _ hp => hp
theorem sub_trans (s t u : List (Nat × Nat)) (h1 : Sub s t) (h2 : Sub t u) : Sub s u := fun p hp => h2 p (h1 p hp)

/-- Compatibility with a larger matching gives compatibility with a part. -/
theorem cpart (u p q : List (Nat × Nat)) (h : Compat u p) (hs : Sub q p) : Compat u q :=
  compat_mono u p u q h (fun _ hx => hx) hs

theorem len1 (k n a : Nat) (hk : k + k + k + k <= n) (ha : a <= k) : a + k <= n :=
  Nat.le_trans (Nat.add_le_add_right ha k)
    (Nat.le_trans (Nat.le_add_right (k + k) k) (Nat.le_trans (Nat.le_add_right (k + k + k) k) hk))

theorem len2 (k n a b : Nat) (hk : k + k + k + k <= n) (ha : a <= k) (hb : b <= k) : a + b + k <= n :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add ha hb) k) (Nat.le_trans (Nat.le_add_right (k + k + k) k) hk)

theorem len3 (k n a b c : Nat) (hk : k + k + k + k <= n) (ha : a <= k) (hb : b <= k) (hc : c <= k) :
    a + b + c + k <= n :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ha hb) hc) k) hk

section
variable {Pg Hl : List Nat} {k : Nat} {T : Fm -> List (Nat × Nat) -> Prop} {H : List (List Fm)}

/-- The conditions used at each node of a derivation. -/
def Ok (Pg Hl : List Nat) (k : Nat) (T : Fm -> List (Nat × Nat) -> Prop) : {G : List Fm} -> TD H G -> Prop
  | _, .hyp G _ => Tr T G
  | _, .em G v _ _ => LineOk Pg Hl k T G /\ KComp Pg Hl k T (Fm.lit v true)
  | _, .orI G l f _ p => Ok Pg Hl k T p /\ LineOk Pg Hl k T (Fm.orL l :: G) /\ LineOk Pg Hl k T (f :: G) /\
      KComp Pg Hl k T (Fm.orL l) /\ E4 T l /\ E1 Pg Hl k T f
  | _, .andNil G => LineOk Pg Hl k T (Fm.andL [] :: G) /\ T (Fm.andL []) []
  | _, .andCons G f l p q => Ok Pg Hl k T p /\ Ok Pg Hl k T q /\ LineOk Pg Hl k T (Fm.andL (f :: l) :: G) /\
      LineOk Pg Hl k T (f :: G) /\ LineOk Pg Hl k T (Fm.andL l :: G) /\ E4 T (dualL l) /\
      E3 T (dual f :: dualL l) /\ KC Pg Hl k T f /\ KComp Pg Hl k T (Fm.andL (f :: l)) /\
      E1 Pg Hl k T f /\ E1 Pg Hl k T (Fm.andL l)
  | _, .cut G f p q => Ok Pg Hl k T p /\ Ok Pg Hl k T q /\ LineOk Pg Hl k T G /\ LineOk Pg Hl k T (f :: G) /\
      LineOk Pg Hl k T (dual f :: G) /\ KC Pg Hl k T f /\ E1 Pg Hl k T f
  | _, .weak G G' _ p => Ok Pg Hl k T p /\ LineOk Pg Hl k T G' /\ LineOk Pg Hl k T G

/-- Every rule keeps truth. -/
theorem tr_of_ok (hk : k + k + k + k <= Hl.length) : forall (G : List Fm) (d : TD H G), Ok Pg Hl k T d -> Tr T G := by
  intro G d
  induction d with
  | hyp G _ => exact fun h => h
  | em G v h1 h2 =>
    intro h r hr
    have rr := h.1.1 r hr
    cases h.2 r rr.1 (len1 k _ _ hk rr.2.1) with
    | intro u hu =>
      cases hu.1 with
      | inl a => exact h.1.2.2.2 r hr _ h1 u a (compat_symm _ _ hu.2)
      | inr b => exact h.1.2.2.2 r hr _ h2 u b (compat_symm _ _ hu.2)
  | orI G l f hf p ih =>
    intro h r hr
    have hc := h.2.1
    have rr := hc.1 r hr
    have e4 := hc.2.2.2 r hr
    cases wit Pg Hl k T (f :: G) h.2.2.1 (ih h.1) r rr.1 (len1 k _ _ hk rr.2.1) with
    | intro B hB =>
      cases hB.2 with
      | intro t ht =>
        cases mem_cons_cases hB.1 with
        | inr bG => exact e4 B (List.Mem.tail _ bG) t ht.1 (compat_symm _ _ ht.2)
        | inl bf =>
          rw [bf] at ht
          have tt := h.2.2.2.2.2 t ht.1
          have m : Mt Pg Hl (r ++ t) := mt_app Pg Hl r t rr.1 tt.1 (compat_symm _ _ ht.2)
          have ml : (r ++ t).length + k <= Hl.length := by
            rw [len_app]; exact len2 k _ _ _ hk rr.2.1 tt.2
          cases h.2.2.2.1 (r ++ t) m ml with
          | intro u hu =>
            cases hu.1 with
            | inl a => exact e4 _ (List.Mem.head G) u a (compat_symm _ _ (cpart u _ r hu.2 (sub_l r t)))
            | inr b => exact h.2.2.2.2.1 u b f hf t ht.1 (cpart u _ t hu.2 (sub_r r t))
  | andNil G =>
    intro h r hr
    exact h.1.2.2.2 r hr _ (List.Mem.head G) [] h.2 (fun _ _ _ hq => nomatch hq)
  | andCons G f l p q ihp ihq =>
    intro h r hr
    have hc := h.2.2.1
    have rr := hc.1 r hr
    have e4 := hc.2.2.2 r hr
    cases wit Pg Hl k T (f :: G) h.2.2.2.1 (ihp h.1) r rr.1 (len1 k _ _ hk rr.2.1) with
    | intro B1 hB1 =>
      cases hB1.2 with
      | intro t1 ht1 =>
        cases mem_cons_cases hB1.1 with
        | inr bG => exact e4 B1 (List.Mem.tail _ bG) t1 ht1.1 (compat_symm _ _ ht1.2)
        | inl bf =>
          rw [bf] at ht1
          have s1 := h.2.2.2.2.2.2.2.2.2.1 t1 ht1.1
          have m1 : Mt Pg Hl (r ++ t1) := mt_app Pg Hl r t1 rr.1 s1.1 (compat_symm _ _ ht1.2)
          have l1 : (r ++ t1).length + k <= Hl.length := by
            rw [len_app]; exact len2 k _ _ _ hk rr.2.1 s1.2
          cases wit Pg Hl k T (Fm.andL l :: G) h.2.2.2.2.1 (ihq h.2.1) (r ++ t1) m1 l1 with
          | intro B2 hB2 =>
            cases hB2.2 with
            | intro t2 ht2 =>
              cases mem_cons_cases hB2.1 with
              | inr bG => exact e4 B2 (List.Mem.tail _ bG) t2 ht2.1 (compat_symm _ _ (cpart t2 _ r ht2.2 (sub_l r t1)))
              | inl ba =>
                rw [ba] at ht2
                have s2 := h.2.2.2.2.2.2.2.2.2.2 t2 ht2.1
                have m2 : Mt Pg Hl ((r ++ t1) ++ t2) := mt_app Pg Hl _ t2 m1 s2.1 (compat_symm _ _ ht2.2)
                have l2 : ((r ++ t1) ++ t2).length + k <= Hl.length := by
                  rw [len_app, len_app]; exact len3 k _ _ _ _ hk rr.2.1 s1.2 s2.2
                have sr : Sub r ((r ++ t1) ++ t2) := sub_trans _ _ _ (sub_l r t1) (sub_l _ t2)
                have st1 : Sub t1 ((r ++ t1) ++ t2) := sub_trans _ _ _ (sub_r r t1) (sub_l _ t2)
                have st2 : Sub t2 ((r ++ t1) ++ t2) := sub_r _ t2
                cases h.2.2.2.2.2.2.2.2.1 _ m2 l2 with
                | intro u hu =>
                  cases hu.1 with
                  | inl a => exact e4 _ (List.Mem.head G) u a (compat_symm _ _ (cpart u _ r hu.2 sr))
                  | inr b =>
                    cases h.2.2.2.2.2.2.1 u b with
                    | intro B3 hB3 =>
                      cases hB3.2 with
                      | intro t3 ht3 =>
                        have c3 : Compat t3 ((r ++ t1) ++ t2) := compat_mono u _ t3 _ hu.2 ht3.2 (fun _ hx => hx)
                        cases mem_cons_cases hB3.1 with
                        | inl bd =>
                          rw [bd] at ht3
                          exact (h.2.2.2.2.2.2.2.1 t3 ht3.1).2.2 t1 ht1.1 (cpart t3 _ t1 c3 st1)
                        | inr bl =>
                          have e : dual (Fm.orL (dualL l)) = Fm.andL l := congrArg Fm.andL (dualL_dual l)
                          have t2' : T (dual (Fm.orL (dualL l))) t2 := by rw [e]; exact ht2.1
                          exact h.2.2.2.2.2.1 t2 t2' B3 bl t3 ht3.1 (compat_symm _ _ (cpart t3 _ t2 c3 st2))
  | cut G f p q ihp ihq =>
    intro h r hr
    have hc := h.2.2.1
    have rr := hc.1 r hr
    have e4 := hc.2.2.2 r hr
    cases wit Pg Hl k T (f :: G) h.2.2.2.1 (ihp h.1) r rr.1 (len1 k _ _ hk rr.2.1) with
    | intro B1 hB1 =>
      cases hB1.2 with
      | intro t1 ht1 =>
        cases mem_cons_cases hB1.1 with
        | inr bG => exact e4 B1 bG t1 ht1.1 (compat_symm _ _ ht1.2)
        | inl bf =>
          rw [bf] at ht1
          have s1 := h.2.2.2.2.2.2 t1 ht1.1
          have m1 : Mt Pg Hl (r ++ t1) := mt_app Pg Hl r t1 rr.1 s1.1 (compat_symm _ _ ht1.2)
          have l1 : (r ++ t1).length + k <= Hl.length := by
            rw [len_app]; exact len2 k _ _ _ hk rr.2.1 s1.2
          cases wit Pg Hl k T (dual f :: G) h.2.2.2.2.1 (ihq h.2.1) (r ++ t1) m1 l1 with
          | intro B2 hB2 =>
            cases hB2.2 with
            | intro t2 ht2 =>
              cases mem_cons_cases hB2.1 with
              | inr bG => exact e4 B2 bG t2 ht2.1 (compat_symm _ _ (cpart t2 _ r ht2.2 (sub_l r t1)))
              | inl bd =>
                rw [bd] at ht2
                exact (h.2.2.2.2.2.1 t2 ht2.1).2.2 t1 ht1.1 (cpart t2 _ t1 ht2.2 (sub_r r t1))
  | weak G G' hs p ih =>
    intro h r hr
    have hc := h.2.1
    have rr := hc.1 r hr
    cases wit Pg Hl k T G h.2.2 (ih h.1) r rr.1 (len1 k _ _ hk rr.2.1) with
    | intro B hB =>
      cases hB.2 with
      | intro t ht => exact hc.2.2.2 r hr B (hs B hB.1) t ht.1 (compat_symm _ _ ht.2)

/-- The empty sequent is never true when the false formula has the empty branch as a false branch. -/
theorem false_not_tr (h0 : T (dual (Fm.orL [])) []) : Not (Tr T []) := fun ht => ht [] h0

/-- A derivation of the empty sequent whose nodes are Ok does not exist. -/
theorem no_refutation (hk : k + k + k + k <= Hl.length) (d : TD H []) (hd : Ok Pg Hl k T d)
    (h0 : T (dual (Fm.orL [])) []) : False :=
  false_not_tr h0 (tr_of_ok hk [] d hd)

end

end Found.Pnp134

#print axioms Found.Pnp134.dual_dual
#print axioms Found.Pnp134.dualL_dual
#print axioms Found.Pnp134.wit
#print axioms Found.Pnp134.sub_l
#print axioms Found.Pnp134.sub_r
#print axioms Found.Pnp134.sub_refl
#print axioms Found.Pnp134.sub_trans
#print axioms Found.Pnp134.cpart
#print axioms Found.Pnp134.len1
#print axioms Found.Pnp134.len2
#print axioms Found.Pnp134.len3
#print axioms Found.Pnp134.tr_of_ok
#print axioms Found.Pnp134.false_not_tr
#print axioms Found.Pnp134.no_refutation

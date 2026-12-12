/-
  T333 piece Mot38. found/Mot38 -- hyperplane sections and the Lefschetz correspondence
  (definition ladder toward the standard conjecture B).

  The coordinate hyperplane x_c = 0 cuts X in the closed subvariety hyp X c (generators of X and the
  linear form x_c, homogeneous of degree 1). The Lefschetz operator L, cup product with the class
  of a hyperplane section, comes from the correspondence lef X c = Delta_X . p1^* (X cap H): the
  diagonal (Mot36) met with the pullback (Mot33) of the hyperplane section, a closed subvariety of
  X x X. Its powers L^k are the k-fold compositions (Mot35 CompNum), and Lambda of the standard
  conjecture B is to be a correspondence inverting L^(n-2i) on primitive parts (window 1, SC_MAP S2).
    * linX, hyp, lef; tdeg_monX0, tdeg_monX, homog_linX, hyp_sub, lef_diag, lef_hyp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot37

namespace Found.Mot38

open DetChain (CRing)
open Found.Mot1 (Pol Homog)
open Found.Mot2 (PVar monX)
open Found.Mot3 (IdSub Sub)
open Found.Mot7 (prodV inId_mem)
open Found.Mot33 (mem_app_l mem_app_r homog_app pull1 meet meet_l meet_r)
open Found.Mot36 (diag)

theorem tdeg_monX0 : forall m, Found.Mot1.tdeg (monX m 0 0) = 0
  | 0 => rfl
  | n + 1 => by
    show 0 + Found.Mot1.tdeg (monX n 0 0) = 0
    rw [tdeg_monX0 n]

theorem tdeg_monX : forall m c a, c < m -> Found.Mot1.tdeg (monX m c a) = a
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, a, _ => by
    show a + Found.Mot1.tdeg (monX n 0 0) = a
    rw [tdeg_monX0 n]
    rfl
  | n + 1, c + 1, a, h => by
    show 0 + Found.Mot1.tdeg (monX n c a) = a
    rw [tdeg_monX n c a (Nat.lt_of_succ_lt_succ h), Nat.zero_add]

section
variable {R : Type} (K : CRing R)

/-- The linear form x_c in n + 1 variables. -/
def linX (n c : Nat) : Pol R := [(K.one, monX (n + 1) c 1)]

theorem homog_linX (n c : Nat) (hc : c < n + 1) : forall g, g ∈ [linX K n c] -> Exists fun d => Homog K d g := by
  intro g hg
  cases hg with
  | head => exact Exists.intro 1 (Found.Mot5.homog_of_terms K 1 _ (And.intro (tdeg_monX (n + 1) c 1 hc) True.intro))
  | tail _ h => exact nomatch h

/-- The hyperplane section X cap (x_c = 0). -/
def hyp (X : PVar K) (c : Nat) (hc : c < X.n + 1) : Sub K X where
  gens := X.gens ++ [linX K X.n c]
  homog := homog_app K _ _ X.homog (homog_linX K X.n c hc)
  contains := fun h hh => inId_mem K h _ (mem_app_l h _ _ hh)

theorem hyp_sub (X : PVar K) (c : Nat) (hc : c < X.n + 1) : IdSub K [linX K X.n c] (hyp K X c hc).gens :=
  fun g hg => inId_mem K g _ (mem_app_r g _ _ hg)

/-- The Lefschetz correspondence: the diagonal met with p1^* of the hyperplane section. -/
def lef (X : PVar K) (c : Nat) (hc : c < X.n + 1) : Sub K (prodV K X X) :=
  meet K (diag K X) (pull1 K X X (hyp K X c hc))

theorem lef_diag (X : PVar K) (c : Nat) (hc : c < X.n + 1) : IdSub K (diag K X).gens (lef K X c hc).gens :=
  meet_l K _ _

theorem lef_hyp (X : PVar K) (c : Nat) (hc : c < X.n + 1) :
    IdSub K (pull1 K X X (hyp K X c hc)).gens (lef K X c hc).gens :=
  meet_r K _ _

end

end Found.Mot38

#print axioms Found.Mot38.tdeg_monX0
#print axioms Found.Mot38.tdeg_monX
#print axioms Found.Mot38.homog_linX
#print axioms Found.Mot38.hyp
#print axioms Found.Mot38.hyp_sub
#print axioms Found.Mot38.lef
#print axioms Found.Mot38.lef_diag
#print axioms Found.Mot38.lef_hyp

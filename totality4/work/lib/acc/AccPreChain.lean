/-
  lib/acc/AccPreChain.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the L′ prefix as a chain of
  Pnp4.enc (window 5 request, 2026-12-20 00:57 PST). encP x w := dblP x ++ (true :: true :: w) is a copy of
  Found.Pnp4.enc. itemP s ++ r = encP s r (itemP_app), natI k ++ r = encP (trP k) r (natI_app); catN (a :: l) ++ r =
  encP (trP a) (catN l ++ r) (catN_app); listI l ++ r = encP (trP |l|) (catN l ++ r) (listI_app); catT (row :: T) ++ r
  = listI row ++ (catT T ++ r) (catT_app); tabI T ++ r = encP (trP |T|) (catT T ++ r) (tabI_app); and
  preT t N B ta tm i0 i1 tg K A bs ++ jb is the chain encP (trP t) (encP (trP N) (encP (trP B) (tabI ta ++ (tabI tm ++
  encP (trP i0) (encP (trP i1) (encP tg (encP (trP K) (listI A ++ encP bs jb)))))))) (preT_chain).
    encP, appA, itemP_app, natI_app, catN_app, listI_app, catT_app, tabI_app, preT_chain
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNoEasy

namespace LibAccPreChain
open LibAccLEnc LibAccLEncT

def encP (x w : List Bool) : List Bool := dblP x ++ (true :: true :: w)

theorem appA : ∀ (a b c : List Bool), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (appA a b c)

theorem itemP_app (s r : List Bool) : itemP s ++ r = encP s r := appA (dblP s) [true, true] r

theorem natI_app (k : Nat) (r : List Bool) : natI k ++ r = encP (trP k) r := itemP_app (trP k) r

theorem catN_app (a : Nat) (l : List Nat) (r : List Bool) : catN (a :: l) ++ r = encP (trP a) (catN l ++ r) := by
  show (natI a ++ catN l) ++ r = _
  rw [appA, natI_app]

theorem listI_app (l : List Nat) (r : List Bool) : listI l ++ r = encP (trP l.length) (catN l ++ r) := by
  show (natI l.length ++ catN l) ++ r = _
  rw [appA, natI_app]

theorem catT_app (row : List Nat) (T : List (List Nat)) (r : List Bool) :
    catT (row :: T) ++ r = listI row ++ (catT T ++ r) := appA _ _ r

theorem tabI_app (T : List (List Nat)) (r : List Bool) : tabI T ++ r = encP (trP T.length) (catT T ++ r) := by
  show (natI T.length ++ catT T) ++ r = _
  rw [appA, natI_app]

/-- **The prefix as an enc chain.** -/
theorem preT_chain (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs jb : List Bool) :
    preT t N B ta tm i0 i1 tg K A bs ++ jb =
      encP (trP t) (encP (trP N) (encP (trP B) (tabI ta ++ (tabI tm ++ encP (trP i0) (encP (trP i1)
        (encP tg (encP (trP K) (listI A ++ encP bs jb)))))))) := by
  unfold preT
  simp only [appA]
  rw [natI_app, natI_app, natI_app, natI_app, natI_app, natI_app, itemP_app, itemP_app]

end LibAccPreChain

#print axioms LibAccPreChain.appA
#print axioms LibAccPreChain.itemP_app
#print axioms LibAccPreChain.natI_app
#print axioms LibAccPreChain.catN_app
#print axioms LibAccPreChain.listI_app
#print axioms LibAccPreChain.catT_app
#print axioms LibAccPreChain.tabI_app
#print axioms LibAccPreChain.preT_chain

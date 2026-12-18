/-
  lang/RootIdxV — lang/RootIdx with level-dependent factors (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward the roots of the
  layer polynomial in Tower.galois). In the layer ℤ[y]/(g) a factorization H = G·B only holds to a finite
  precision, so the factor used at level N is a Hensel factor G N (and cofactor B N) of that level. The test for
  index i at level N is lang/RootFix.pT on G N and s i N. When the factors are compatible,
      G (N+1)(x) ≡ G N (x)   modulo the level-N modulus P N + 2, for every x,
  a passing test at level N + 1 still passes at level N (mono_idxV), and lang/RootSel.count_family gives the same
  conclusion as lang/RootIdx.pick_idx (pick_idxV); the count bounds come from lang/RootFix.bound_int at each level,
  with the degree a + 1 of every G N fixed (bound_idxV, pick_idx_intV).
    mono_idxV, pick_idxV, bound_idxV, pick_idx_intV
  Lean 4 core plus lang/RootIdx; proofs by hand (lib_ring), no axioms.
-/
import lang.RootIdx
import lib.RingTac

namespace RootIdxV

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)
open HSplitC (AllPair)
open HSplitD (tri)
open FiltCount (filt)
open DivTestK (dvK dvK_true dvK_of)
open RootFix (pT iota_nat_mul)

/-- **with compatible level factors, a passing test at level N + 1 passes at level N.** -/
theorem mono_idxV (P : Nat → Nat) (g : List Int) (G : Nat → List (QT intR intZT g))
    (s : Nat → Nat → QT intR intZT g) (N i : Nat) (hP : Exists fun c : Nat => P (N + 1) + 1 + 1 = (P N + 1 + 1) * c)
    (hGc : Exists fun E : QT intR intZT g => ev (qRing intR intZT g) (G (N + 1)) (s i (N + 1))
      = (qRing intR intZT g).add (ev (qRing intR intZT g) (G N) (s i (N + 1)))
        ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) E))
    (hcomp : Exists fun t : QT intR intZT g => s i (N + 1)
      = (qRing intR intZT g).add (s i N) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) t))
    (h : pT P g (G (N + 1)) (N + 1) (s i (N + 1)) = true) : pT P g (G N) N (s i N) = true := by
  obtain ⟨a', ha'⟩ := dvK_true (P (N + 1)) g _ h
  obtain ⟨c, hc⟩ := hP
  obtain ⟨t, ht⟩ := hcomp
  obtain ⟨F, hF⟩ := hGc
  obtain ⟨E, hE⟩ := ConjSeq.ev_cong (qRing intR intZT g) (s i N)
    ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) t (G N)
  have e1 : ev (qRing intR intZT g) (G N) (s i (N + 1)) = (qRing intR intZT g).add (ev (qRing intR intZT g) (G N) (s i N))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) E) := by
    rw [ht]
    exact hE
  have e3 : ev (qRing intR intZT g) (G N) (s i N) = (qRing intR intZT g).add
      (ev (qRing intR intZT g) (G (N + 1)) (s i (N + 1)))
      ((qRing intR intZT g).neg ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1)))
        ((qRing intR intZT g).add E F))) := by
    rw [hF, e1]
    lib_ring
  have e2 : ev (qRing intR intZT g) (G N) (s i N) = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1)))
      ((qRing intR intZT g).add ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat c)) a')
        ((qRing intR intZT g).neg ((qRing intR intZT g).add E F))) := by
    rw [e3, ha', hc, iota_nat_mul g (P N + 1 + 1) c]
    lib_ring
  show dvK (P N) g (ev (qRing intR intZT g) (G N) (s i N)) = true
  rw [e2]
  exact dvK_of (P N) g _

/-- **the same indices pass at every level, exactly a of them, with level factors.** -/
theorem pick_idxV (P Q : Nat → Nat) (g : List Int) (G B : Nat → List (QT intR intZT g))
    (s : Nat → Nat → QT intR intZT g) (l : List Nat) (a b : Nat)
    (hdich : ∀ N i, i ∈ l →
      Or (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) (G N) (s i N)
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) w)
        (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) (B N) (s i N)
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (Q N + 1 + 1))) w))
    (hP : ∀ N, Exists fun c : Nat => P (N + 1) + 1 + 1 = (P N + 1 + 1) * c)
    (hGc : ∀ N i, i ∈ l → Exists fun E : QT intR intZT g => ev (qRing intR intZT g) (G (N + 1)) (s i (N + 1))
      = (qRing intR intZT g).add (ev (qRing intR intZT g) (G N) (s i (N + 1)))
        ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) E))
    (hcomp : ∀ N i, i ∈ l → Exists fun t : QT intR intZT g => s i (N + 1)
      = (qRing intR intZT g).add (s i N) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) t))
    (hp : ∀ N, (filt (fun i => pT P g (G N) N (s i N)) l).length ≤ a)
    (hq : ∀ N, (filt (fun i => pT Q g (B N) N (s i N)) l).length ≤ b) (hab : a + b = l.length) :
    (∀ N, (filt (fun i => pT P g (G N) N (s i N)) l).length = a) ∧
      ∀ N i, i ∈ l → pT P g (G N) N (s i N) = pT P g (G 0) 0 (s i 0) :=
  RootSel.count_family (fun N i => pT P g (G N) N (s i N)) (fun N i => pT Q g (B N) N (s i N)) l a b
    (fun N i hi hf => match hdich N i hi with
      | Or.inl ⟨w, hw⟩ => False.elim (RootFix.pT_false P g (G N) N (s i N) hf w hw)
      | Or.inr ⟨w, hw⟩ => by
        show dvK (Q N) g (ev (qRing intR intZT g) (B N) (s i N)) = true
        rw [hw]
        exact dvK_of (Q N) g w)
    hp hq hab (fun N i hi h => mono_idxV P g G s N i (hP N) (hGc N i hi) (hcomp N i hi) h)

/-- **the count bound at level N for the level factor.** -/
theorem bound_idxV (g : List Int) (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g)) (l' d : Nat)
    (P : Nat → Nat) (G : Nat → List (QT intR intZT g)) (i0 a : Nat)
    (hi : ∀ N, coef (qRing intR intZT g) (G N) i0 = (qRing intR intZT g).one)
    (ha : ∀ N, (G N).length = a + 1)
    (hc : ∀ K, Exists fun c : Nat => P K + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri (a + 1)) * c)
    (s : Nat → Nat → QT intR intZT g) (l : List Nat) (N : Nat)
    (hl : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri (a + 1)))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (l.map fun i => s i N)) :
    (filt (fun i => pT P g (G N) N (s i N)) l).length ≤ a := by
  rw [RootIdx.filt_map (pT P g (G N) N) (fun i => s i N) l]
  have hc' : ∀ K, Exists fun c : Nat => P K + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri (G N).length) * c := by
    rw [ha N]
    exact hc
  have hl' : AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri (G N).length))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (l.map fun i => s i N) := by
    rw [ha N]
    exact hl
  exact RootFix.bound_int g hg Zq l' d P (G N) i0 (hi N) hc' (l.map fun i => s i N) hl' a (ha N) N

/-- **the roots of the level factors chosen consistently along the root sequences.** -/
theorem pick_idx_intV (g : List Int) (hg : 1 ≤ g.length) (Zq : ZTest (qRing intR intZT g)) (l' d : Nat)
    (P Q : Nat → Nat) (G B : Nat → List (QT intR intZT g)) (s : Nat → Nat → QT intR intZT g) (l : List Nat)
    (a b i0 j0 : Nat)
    (hi : ∀ N, coef (qRing intR intZT g) (G N) i0 = (qRing intR intZT g).one)
    (hj : ∀ N, coef (qRing intR intZT g) (B N) j0 = (qRing intR intZT g).one)
    (ha : ∀ N, (G N).length = a + 1) (hb : ∀ N, (B N).length = b + 1) (hab : a + b = l.length)
    (hdich : ∀ N i, i ∈ l →
      Or (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) (G N) (s i N)
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) w)
        (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) (B N) (s i N)
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (Q N + 1 + 1))) w))
    (hP : ∀ N, Exists fun c : Nat => P (N + 1) + 1 + 1 = (P N + 1 + 1) * c)
    (hGc : ∀ N i, i ∈ l → Exists fun E : QT intR intZT g => ev (qRing intR intZT g) (G (N + 1)) (s i (N + 1))
      = (qRing intR intZT g).add (ev (qRing intR intZT g) (G N) (s i (N + 1)))
        ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) E))
    (hcomp : ∀ N i, i ∈ l → Exists fun t : QT intR intZT g => s i (N + 1)
      = (qRing intR intZT g).add (s i N) ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (P N + 1 + 1))) t))
    (hcP : ∀ K, Exists fun c : Nat => P K + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri (a + 1)) * c)
    (hcQ : ∀ K, Exists fun c : Nat => Q K + 1 + 1 = (l' + 2) ^ ((d + 1) ^ tri (b + 1)) * c)
    (hlG : ∀ N, AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri (a + 1)))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (l.map fun i => s i N))
    (hlB : ∀ N, AllPair (qRing intR intZT g)
      ((iota intR intZT g).f (Int.ofNat ((l' + 2) ^ ((d + 1) ^ tri (b + 1)))))
      ((iota intR intZT g).f (Int.ofNat (d + 1))) (l.map fun i => s i N)) :
    (∀ N, (filt (fun i => pT P g (G N) N (s i N)) l).length = a) ∧
      ∀ N i, i ∈ l → pT P g (G N) N (s i N) = pT P g (G 0) 0 (s i 0) :=
  pick_idxV P Q g G B s l a b hdich hP hGc hcomp
    (fun N => bound_idxV g hg Zq l' d P G i0 a hi ha hcP s l N (hlG N))
    (fun N => bound_idxV g hg Zq l' d Q B j0 b hj hb hcQ s l N (hlB N)) hab

end RootIdxV

#print axioms RootIdxV.mono_idxV
#print axioms RootIdxV.pick_idxV
#print axioms RootIdxV.bound_idxV
#print axioms RootIdxV.pick_idx_intV

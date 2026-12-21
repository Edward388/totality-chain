/-
  lib/acc/AccPrgHybStr.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side (window 5 split, REQUESTS
  2026-12-19 19:28): hybrid strings and their counts. For a generator G (seeds of length r, outputs of length m) and
  a distinguisher D : List Bool → Bool, hybrid i at seed s and uniform word u is D (first i bits of G s ++ bits of u
  from position i on); H i counts the true values over all (s, u). Hybrid 0 is 2^r · #D on the uniform cube, hybrid m
  is 2^m · #D on the generator outputs, so a count gap above m·δ gives two neighbouring hybrids with gap above δ.
    tk, dp, hyb, H                 definitions (own take/drop on lists)
    sum_one, sum_congr_len         Σ 1 = length, pointwise equality on words of length ell
    tk_full, dp_full, app_nil'     |l| = m ⇒ tk m l = l, dp m l = [], l ++ [] = l
    H_zero, H_full                 H 0 = 2^r · cnt D (cube m), H m = 2^m · cnt (D ∘ G) (cube r)
    prg_hyb_up, prg_hyb_down       the count gap passes to neighbouring hybrids
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPrgHyb

namespace LibAccPrgHybStr
open LibAccSmallBias LibAccUnionL LibAccEwSplit LibAccEwHit LibAccEwProb LibAccPrgHyb

def tk : Nat → List Bool → List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | i + 1, b :: l => b :: tk i l

def dp : Nat → List Bool → List Bool
  | 0, l => l
  | _ + 1, [] => []
  | i + 1, _ :: l => dp i l

def hyb (G : List Bool → List Bool) (D : List Bool → Bool) (i : Nat) (s u : List Bool) : Bool :=
  D (tk i (G s) ++ dp i u)

def H (G : List Bool → List Bool) (D : List Bool → Bool) (r m i : Nat) : Nat :=
  sumS (fun s => sumS (fun u => bv (hyb G D i s u)) (cube m)) (cube r)

theorem sum_one {X : Type} : ∀ l : List X, sumS (fun _ => 1) l = l.length
  | [] => rfl
  | _ :: l => by show 1 + sumS (fun _ => 1) l = l.length + 1; rw [sum_one l, Nat.add_comm]

theorem sum_congr_len (ell : Nat) (S T : List Bool → Nat) (h : ∀ x : List Bool, x.length = ell → S x = T x) :
    ∀ l, AllLen ell l → sumS S l = sumS T l
  | [], _ => rfl
  | w :: l, ⟨hw, hl⟩ => by
    show S w + sumS S l = T w + sumS T l
    rw [h w hw, sum_congr_len ell S T h l hl]

theorem tk_full : ∀ (l : List Bool), tk l.length l = l
  | [] => rfl
  | b :: l => congrArg (b :: ·) (tk_full l)

theorem dp_full : ∀ (l : List Bool), dp l.length l = []
  | [] => rfl
  | _ :: l => dp_full l

theorem app_nil' : ∀ l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (b :: ·) (app_nil' l)

theorem sum_const_cube (c : Nat) (ell : Nat) : sumS (fun _ => c) (cube ell) = 2 ^ ell * c := by
  rw [sumS_const, sum_one, LibAccEwAvg.len_cube]

/-- **Hybrid 0 is the uniform count.** -/
theorem H_zero (G : List Bool → List Bool) (D : List Bool → Bool) (r m : Nat) :
    H G D r m 0 = 2 ^ r * cntT D (cube m) := by
  show sumS (fun _ => sumS (fun u => bv (D u)) (cube m)) (cube r) = _
  rw [sum_const_cube, cnt_bridge]

/-- **Hybrid m is the generator count.** -/
theorem H_full (G : List Bool → List Bool) (D : List Bool → Bool) (r m : Nat)
    (hG : ∀ s : List Bool, s.length = r → (G s).length = m) :
    H G D r m m = 2 ^ m * cntT (fun s => D (G s)) (cube r) := by
  show sumS (fun s => sumS (fun u => bv (D (tk m (G s) ++ dp m u))) (cube m)) (cube r) = _
  rw [cnt_bridge]
  have e : ∀ s : List Bool, s.length = r →
      sumS (fun u => bv (D (tk m (G s) ++ dp m u))) (cube m) = 2 ^ m * bv (D (G s)) := by
    intro s hs
    have e2 : ∀ u : List Bool, u.length = m → bv (D (tk m (G s) ++ dp m u)) = bv (D (G s)) := by
      intro u hu
      have h1 : tk m (G s) = G s := by rw [← hG s hs]; exact tk_full (G s)
      have h2 : dp m u = [] := by rw [← hu]; exact dp_full u
      rw [h1, h2, app_nil']
    rw [sum_congr_len m _ _ e2 _ (LibAccEwAvg.all_cube m), sum_const_cube]
  rw [sum_congr_len r _ _ e _ (LibAccEwAvg.all_cube r)]
  exact (sumS_mul' _ _ _)
where
  sumS_mul' (c : Nat) (S : List Bool → Nat) : ∀ l : List (List Bool), sumS (fun s => c * S s) l = c * sumS S l
    | [] => (Nat.mul_zero c).symm
    | s :: l => by
      show c * S s + sumS (fun s => c * S s) l = c * (S s + sumS S l)
      rw [sumS_mul' c S l, Nat.left_distrib]

/-- **The generator count gap passes to neighbouring hybrids (generator side larger).** -/
theorem prg_hyb_up (G : List Bool → List Bool) (D : List Bool → Bool) (r m d : Nat)
    (hG : ∀ s : List Bool, s.length = r → (G s).length = m)
    (hgap : 2 ^ r * cntT D (cube m) + m * d < 2 ^ m * cntT (fun s => D (G s)) (cube r)) :
    ∃ i, i < m ∧ H G D r m i + d < H G D r m (i + 1) := by
  refine hyb_up (H G D r m) d m ?_
  rw [H_zero, H_full G D r m hG]; exact hgap

/-- **The generator count gap passes to neighbouring hybrids (uniform side larger).** -/
theorem prg_hyb_down (G : List Bool → List Bool) (D : List Bool → Bool) (r m d : Nat)
    (hG : ∀ s : List Bool, s.length = r → (G s).length = m)
    (hgap : 2 ^ m * cntT (fun s => D (G s)) (cube r) + m * d < 2 ^ r * cntT D (cube m)) :
    ∃ i, i < m ∧ H G D r m (i + 1) + d < H G D r m i := by
  refine hyb_down (H G D r m) d m ?_
  rw [H_zero, H_full G D r m hG]; exact hgap

end LibAccPrgHybStr

#print axioms LibAccPrgHybStr.sum_one
#print axioms LibAccPrgHybStr.sum_congr_len
#print axioms LibAccPrgHybStr.tk_full
#print axioms LibAccPrgHybStr.dp_full
#print axioms LibAccPrgHybStr.app_nil'
#print axioms LibAccPrgHybStr.sum_const_cube
#print axioms LibAccPrgHybStr.H_zero
#print axioms LibAccPrgHybStr.H_full
#print axioms LibAccPrgHybStr.prg_hyb_up
#print axioms LibAccPrgHybStr.prg_hyb_down

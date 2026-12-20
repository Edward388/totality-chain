/-
  lang/SCBLefDec — SC_MAP step S11-B5f: the Lefschetz decomposition from hard Lefschetz (the source of the strings
  w_t of lang/SCBSep.lefB_of_lam). In the graded model of lang/SCBLamHL (weights wt i ≤ 2N, L of weight 2, hard
  Lefschetz as the surjectivity hypothesis surj, no sorry), a homogeneous v of weight m + 2 below the middle
  (m + 2 + k = N) splits as v = p + L u with u of weight m and p primitive, L^(k+1) p = 0 (prim_step: u is the
  preimage of L^(k+1) v under L^(k+2)). Iterating, every homogeneous v of weight m with m + k = N is
      v = p_0 + L (p_1 + L (p_2 + …))      (lsum, Horner form)
  with p_t homogeneous of weight m − 2t and primitive, L^(k+2t+1) p_t = 0 (Good; lef_dec, lef_dec_all); in weights
  0 and 1 the vector itself is primitive, since L^(k+1) v has weight above 2N (top_zero).
    lsum, Good, lt1, lt2, top_zero, prim_step, lef_dec, lef_dec_all
  Lean 4 core plus lang/SCBLamHL; proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.SCBLamHL
import lib.IntRing
import lib.Semi

namespace SCBLefDec

open SCBLamHL

/-- p_0 + L (p_1 + L (p_2 + …)). -/
def lsum {I : Type} (L : (I → Int) → I → Int) : List (I → Int) → I → Int
  | [] => fun _ => 0
  | p :: ps => fun i => p i + L (lsum L ps) i

/-- p_t homogeneous of weight m − 2t and primitive (L^(k+2t+1) p_t = 0). -/
def Good {I : Type} (wt : I → Nat) (L : (I → Int) → I → Int) : Nat → Nat → List (I → Int) → Prop
  | _, _, [] => True
  | m, k, p :: ps => Hom wt m p ∧ Z (it L (k + 1) p) ∧ ∀ m', m' + 2 = m → Good wt L m' (k + 2) ps

theorem lt1 (a b : Nat) (h : b = a + 1) : a < b := h ▸ Nat.lt_succ_self a

theorem lt2 (a b : Nat) (h : b = a + 1 + 1) : a < b := h ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self a)

/-- a homogeneous vector of weight above 2N is zero. -/
theorem top_zero {I : Type} (wt : I → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N) (e : Nat) (v : I → Int)
    (hv : Hom wt e v) (he : N + N < e) : Z v :=
  fun i => hv i (fun h => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (show e ≤ N + N from h ▸ hbd i) he))

/-- **one Lefschetz step: v = (v − L u) + L u with v − L u primitive.** -/
theorem prim_step {I : Type} (wt : I → Nat) (N : Nat) (L : (I → Int) → I → Int) (hL : Lin L)
    (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (surj : ∀ m k, m + k = N → ∀ y : I → Int, Hom wt (m + k + k) y →
      Exists fun u : I → Int => Hom wt m u ∧ PEq (it L k u) y)
    (m k : Nat) (hN : m + (k + 1 + 1) = N) (v : I → Int) (hv : Hom wt (m + 1 + 1) v) :
    Exists fun u : I → Int => Hom wt m u ∧ Z (it L (k + 1) (fun j => v j - L u j)) := by
  obtain ⟨u, hu, hpu⟩ := surj m (k + 1 + 1) hN (it L (k + 1) v)
    (hom_tr wt _ _ _ (by lib_nat : m + 1 + 1 + (k + 1) + (k + 1) = m + (k + 1 + 1) + (k + 1 + 1))
      (it_hom wt L hLw (k + 1) (m + 1 + 1) v hv))
  refine ⟨u, hu, fun i => ?_⟩
  rw [it_sub L hL (k + 1) v (L u) i]
  show it L (k + 1) v i - it L (k + 1) (L u) i = 0
  rw [it_L L hL (k + 1) u i, hpu i]
  exact sub_self' _

/-- **the Lefschetz decomposition below the middle.** -/
theorem lef_dec {I : Type} (wt : I → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N) (L : (I → Int) → I → Int)
    (hL : Lin L) (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (surj : ∀ m k, m + k = N → ∀ y : I → Int, Hom wt (m + k + k) y →
      Exists fun u : I → Int => Hom wt m u ∧ PEq (it L k u) y) :
    ∀ n m k, m < n → m + k = N → ∀ v : I → Int, Hom wt m v →
      Exists fun ps : List (I → Int) => Good wt L m k ps ∧ PEq v (lsum L ps)
  | 0, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, m, k, hm, hN, v, hv => by
    cases m with
    | zero =>
      refine ⟨[v], ⟨hv, top_zero wt N hbd _ _ (it_hom wt L hLw (k + 1) 0 v hv) ?_, fun m' e => Nat.noConfusion e⟩,
        fun i => ?_⟩
      · rw [← hN]
        exact lt2 _ _ (by lib_nat)
      · show v i = v i + L (lsum L []) i
        rw [zero_map L hL (lsum L []) (fun _ => rfl) i]
        lib_int
    | succ m1 =>
      cases m1 with
      | zero =>
        refine ⟨[v], ⟨hv, top_zero wt N hbd _ _ (it_hom wt L hLw (k + 1) (0 + 1) v hv) ?_,
          fun m' e => Nat.noConfusion (Nat.succ.inj e)⟩, fun i => ?_⟩
        · rw [← hN]
          exact lt1 _ _ (by lib_nat)
        · show v i = v i + L (lsum L []) i
          rw [zero_map L hL (lsum L []) (fun _ => rfl) i]
          lib_int
      | succ m2 =>
        obtain ⟨u, hu, hp⟩ := prim_step wt N L hL hLw surj m2 k (by rw [← hN]; lib_nat) v hv
        obtain ⟨ps, hps, hpe⟩ := lef_dec wt N hbd L hL hLw surj n m2 (k + 1 + 1)
          (Nat.lt_trans (Nat.lt_succ_self m2) (Nat.lt_of_succ_lt_succ hm)) (by rw [← hN]; lib_nat) u hu
        refine ⟨(fun j => v j - L u j) :: ps, ⟨hom_sub wt _ v (L u) hv (hLw m2 u hu), hp, fun m' e => ?_⟩, fun i => ?_⟩
        · have hm' : m' = m2 := Nat.succ.inj (Nat.succ.inj e)
          rw [hm']
          exact hps
        · show v i = (v i - L u i) + L (lsum L ps) i
          rw [hL.ext _ _ (fun j => (hpe j).symm) i]
          lib_int

/-- **every homogeneous vector of weight m ≤ N is a Horner sum of primitive vectors.** -/
theorem lef_dec_all {I : Type} (wt : I → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N) (L : (I → Int) → I → Int)
    (hL : Lin L) (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (surj : ∀ m k, m + k = N → ∀ y : I → Int, Hom wt (m + k + k) y →
      Exists fun u : I → Int => Hom wt m u ∧ PEq (it L k u) y)
    (m k : Nat) (hN : m + k = N) (v : I → Int) (hv : Hom wt m v) :
    Exists fun ps : List (I → Int) => Good wt L m k ps ∧ PEq v (lsum L ps) :=
  lef_dec wt N hbd L hL hLw surj (m + 1) m k (Nat.lt_succ_self m) hN v hv

end SCBLefDec

#print axioms SCBLefDec.lsum
#print axioms SCBLefDec.Good
#print axioms SCBLefDec.lt1
#print axioms SCBLefDec.lt2
#print axioms SCBLefDec.top_zero
#print axioms SCBLefDec.prim_step
#print axioms SCBLefDec.lef_dec
#print axioms SCBLefDec.lef_dec_all

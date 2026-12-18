/-
  lang/SCBStr — SC_MAP step S11-B4c-2c-6: the Lefschetz string through a lowest-weight vector on the product of two
  strings (lang/SCBTwo). For v with Λ₂ v = 0 and h₂ v = w v, and L₂ⁿ v (it2), the relation [L₂, Λ₂] = h₂ (comm2)
  and the weights h₂ L₂ⁿ v = (w + 2n) L₂ⁿ v (wtL2, it2_wt) give
      Λ₂ L₂^(n+1) v = −(n + 1)(w + n) L₂ⁿ v                                                      (str)
  so on the lowest-weight vector v_k of lang/SCBPrim (w = 2k − m − m′) the string L₂ⁿ v_k ends where
  n = m + m′ − 2k (str_k): the strings of the Clebsch–Gordan decomposition. L₂ respects pointwise equality and
  scalars (L2_ext, L2_scal), so no function equalities are used.
    it2, L2_ext, L2_scal, wtL2, it2_wt, str, str_k
  Lean 4 core plus lang/SCBPrim (lib_int); proofs by hand, no axioms.
-/
import lang.SCBPrim

namespace SCBStr

open SCLam SCBTwo

/-- L₂ⁿ v. -/
def it2 : Nat → (Nat → Nat → Int) → Nat → Nat → Int
  | 0, v => v
  | n + 1, v => L2 (it2 n v)

theorem L2_ext (u u' : Nat → Nat → Int) (h : ∀ j j', u j j' = u' j j') : ∀ j j', L2 u j j' = L2 u' j j'
  | 0, 0 => rfl
  | j + 1, 0 => by
    show u j 0 + 0 = u' j 0 + 0
    rw [h j 0]
  | 0, j' + 1 => by
    show 0 + u 0 j' = 0 + u' 0 j'
    rw [h 0 j']
  | j + 1, j' + 1 => by
    show u j (j' + 1) + u (j + 1) j' = u' j (j' + 1) + u' (j + 1) j'
    rw [h j (j' + 1), h (j + 1) j']

theorem L2_scal (c : Int) (u : Nat → Nat → Int) : ∀ j j', L2 (fun a b => c * u a b) j j' = c * L2 u j j'
  | 0, 0 => by
    show (0 : Int) + 0 = c * (0 + 0)
    lib_int
  | j + 1, 0 => by
    show c * u j 0 + 0 = c * (u j 0 + 0)
    lib_int
  | 0, j' + 1 => by
    show 0 + c * u 0 j' = c * (0 + u 0 j')
    lib_int
  | j + 1, j' + 1 => by
    show c * u j (j' + 1) + c * u (j + 1) j' = c * (u j (j' + 1) + u (j + 1) j')
    lib_int

/-- L₂ raises the h₂-weight by 2. -/
theorem wtL2 (m m' w : Int) (u : Nat → Nat → Int) (hu : ∀ j j', h2 m m' u j j' = w * u j j') :
    ∀ j j', h2 m m' (L2 u) j j' = (w + 2) * L2 u j j'
  | 0, 0 => by
    show (2 * Int.ofNat 0 - m + (2 * Int.ofNat 0 - m')) * (0 + 0) = (w + 2) * (0 + 0)
    lib_int
  | j + 1, 0 => by
    have a := hu j 0
    show (2 * Int.ofNat (j + 1) - m + (2 * Int.ofNat 0 - m')) * (u j 0 + 0) = (w + 2) * (u j 0 + 0)
    have e : (2 * Int.ofNat (j + 1) - m + (2 * Int.ofNat 0 - m')) * (u j 0 + 0)
        = (2 * Int.ofNat j - m + (2 * Int.ofNat 0 - m')) * u j 0 + 2 * u j 0 := by
      rw [ofNat_succ]
      lib_int
    rw [e]
    show h2 m m' u j 0 + 2 * u j 0 = (w + 2) * (u j 0 + 0)
    rw [a]
    lib_int
  | 0, j' + 1 => by
    have a := hu 0 j'
    show (2 * Int.ofNat 0 - m + (2 * Int.ofNat (j' + 1) - m')) * (0 + u 0 j') = (w + 2) * (0 + u 0 j')
    have e : (2 * Int.ofNat 0 - m + (2 * Int.ofNat (j' + 1) - m')) * (0 + u 0 j')
        = (2 * Int.ofNat 0 - m + (2 * Int.ofNat j' - m')) * u 0 j' + 2 * u 0 j' := by
      rw [ofNat_succ]
      lib_int
    rw [e]
    show h2 m m' u 0 j' + 2 * u 0 j' = (w + 2) * (0 + u 0 j')
    rw [a]
    lib_int
  | j + 1, j' + 1 => by
    have a := hu j (j' + 1)
    have b := hu (j + 1) j'
    show (2 * Int.ofNat (j + 1) - m + (2 * Int.ofNat (j' + 1) - m')) * (u j (j' + 1) + u (j + 1) j')
      = (w + 2) * (u j (j' + 1) + u (j + 1) j')
    have e : (2 * Int.ofNat (j + 1) - m + (2 * Int.ofNat (j' + 1) - m')) * (u j (j' + 1) + u (j + 1) j')
        = (2 * Int.ofNat j - m + (2 * Int.ofNat (j' + 1) - m')) * u j (j' + 1) + 2 * u j (j' + 1)
          + ((2 * Int.ofNat (j + 1) - m + (2 * Int.ofNat j' - m')) * u (j + 1) j' + 2 * u (j + 1) j') := by
      rw [ofNat_succ j, ofNat_succ j']
      lib_int
    rw [e]
    show h2 m m' u j (j' + 1) + 2 * u j (j' + 1) + (h2 m m' u (j + 1) j' + 2 * u (j + 1) j')
      = (w + 2) * (u j (j' + 1) + u (j + 1) j')
    rw [a, b]
    lib_int

/-- h₂ L₂ⁿ v = (w + 2n) L₂ⁿ v. -/
theorem it2_wt (m m' w : Int) (v : Nat → Nat → Int) (hw : ∀ j j', h2 m m' v j j' = w * v j j') :
    ∀ n j j', h2 m m' (it2 n v) j j' = (w + 2 * Int.ofNat n) * it2 n v j j'
  | 0, j, j' => by
    show h2 m m' v j j' = (w + 2 * Int.ofNat 0) * v j j'
    rw [hw j j']
    show w * v j j' = (w + 2 * 0) * v j j'
    lib_int
  | n + 1, j, j' => by
    show h2 m m' (L2 (it2 n v)) j j' = (w + 2 * Int.ofNat (n + 1)) * L2 (it2 n v) j j'
    rw [wtL2 m m' (w + 2 * Int.ofNat n) (it2 n v) (it2_wt m m' w v hw n) j j', ofNat_succ n]
    show (w + 2 * Int.ofNat n + 2) * L2 (it2 n v) j j' = (w + 2 * (Int.ofNat n + 1)) * L2 (it2 n v) j j'
    lib_int

/-- **Λ₂ L₂^(n+1) v = −(n + 1)(w + n) L₂ⁿ v for a lowest-weight vector v of weight w.** -/
theorem str (m m' w : Int) (v : Nat → Nat → Int) (hv0 : ∀ j j', Λ2 m m' v j j' = 0)
    (hw : ∀ j j', h2 m m' v j j' = w * v j j') :
    ∀ n j j', Λ2 m m' (it2 (n + 1) v) j j' = -(Int.ofNat (n + 1) * (w + Int.ofNat n)) * it2 n v j j'
  | 0, j, j' => by
    have z : L2 (Λ2 m m' v) j j' = 0 :=
      (L2_ext _ (fun a b => 0 * v a b) (fun a b => (hv0 a b).trans (by show (0 : Int) = 0 * v a b; lib_int)) j j').trans
        ((L2_scal 0 v j j').trans (by lib_int))
    have c := comm2 m m' v j j'
    rw [z, hw j j'] at c
    show Λ2 m m' (L2 v) j j' = -(Int.ofNat (0 + 1) * (w + Int.ofNat 0)) * v j j'
    calc Λ2 m m' (L2 v) j j' = -(0 - Λ2 m m' (L2 v) j j') := by lib_int
      _ = -(w * v j j') := by rw [c]
      _ = -(Int.ofNat (0 + 1) * (w + Int.ofNat 0)) * v j j' := by
          show -(w * v j j') = -(1 * (w + 0)) * v j j'
          lib_int
  | n + 1, j, j' => by
    have e1 : L2 (Λ2 m m' (it2 (n + 1) v)) j j'
        = -(Int.ofNat (n + 1) * (w + Int.ofNat n)) * it2 (n + 1) v j j' :=
      (L2_ext _ (fun a b => -(Int.ofNat (n + 1) * (w + Int.ofNat n)) * it2 n v a b)
        (fun a b => str m m' w v hv0 hw n a b) j j').trans (L2_scal _ (it2 n v) j j')
    have c := comm2 m m' (it2 (n + 1) v) j j'
    rw [e1, it2_wt m m' w v hw (n + 1) j j'] at c
    show Λ2 m m' (L2 (it2 (n + 1) v)) j j'
      = -(Int.ofNat (n + 1 + 1) * (w + Int.ofNat (n + 1))) * it2 (n + 1) v j j'
    calc Λ2 m m' (L2 (it2 (n + 1) v)) j j'
        = -(Int.ofNat (n + 1) * (w + Int.ofNat n)) * it2 (n + 1) v j j'
          - (-(Int.ofNat (n + 1) * (w + Int.ofNat n)) * it2 (n + 1) v j j' - Λ2 m m' (L2 (it2 (n + 1) v)) j j') := by lib_int
      _ = -(Int.ofNat (n + 1) * (w + Int.ofNat n)) * it2 (n + 1) v j j'
          - (w + 2 * Int.ofNat (n + 1)) * it2 (n + 1) v j j' := by rw [c]
      _ = -(Int.ofNat (n + 1 + 1) * (w + Int.ofNat (n + 1))) * it2 (n + 1) v j j' := by
          rw [ofNat_succ (n + 1), ofNat_succ n]
          lib_int

/-- **the string through the lowest-weight vector v_k of the product.** -/
theorem str_k (m m' : Int) (k : Nat) :
    ∀ n j j', Λ2 m m' (it2 (n + 1) (SCBPrim.pv m m' k)) j j'
      = -(Int.ofNat (n + 1) * (2 * Int.ofNat k - m - m' + Int.ofNat n)) * it2 n (SCBPrim.pv m m' k) j j' :=
  str m m' (2 * Int.ofNat k - m - m') (SCBPrim.pv m m' k) (SCBPrim.prim_k m m' k) (SCBPrim.wt_k m m' k)

end SCBStr

#print axioms SCBStr.it2
#print axioms SCBStr.L2_ext
#print axioms SCBStr.L2_scal
#print axioms SCBStr.wtL2
#print axioms SCBStr.it2_wt
#print axioms SCBStr.str
#print axioms SCBStr.str_k

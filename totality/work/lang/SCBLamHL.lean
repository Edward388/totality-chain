/-
  lang/SCBLamHL — SC_MAP step S11-B4c-2d: Λ is unique on a graded space with hard Lefschetz (the step identifying
  Λ_(X×Y) with Λ_X ⊗ 1 + 1 ⊗ Λ_Y, with hard Lefschetz for X × Y taken as a hypothesis, no sorry). Vectors are
  coordinate functions on an index type with weights wt i ≤ 2N (true weight wt i − N); L raises the weight by 2,
  and hard Lefschetz says that L^k is injective on weight N − k and maps it onto weight N + k (inj, surj). If D is
  additive, has weight −2 and commutes with L, then D kills every homogeneous vector (kill, kill_all), by induction
  on the weight: below the middle, v − L u is primitive for the u with L^(k+2) u = L^(k+1) v, and L^(k+2) D(v − L u)
  = L D L^(k+1)(v − L u) = 0; above the middle, v = L^k u. So two operators Λ1, Λ2 of weight −2 with
  [L, Λ1] = [L, Λ2] agree on homogeneous vectors (lam_unique_hl).
    PEq, Z, Hom, Lin, sub_self', sub_zero', zero_map, it, it_ext, it_sub, it_comm, it_L, hom_sub, hom_tr, it_hom,
    le_dest, le_cancel_r, kill, kill_all, lam_unique_hl
  Lean 4 core plus lib/IntRing (lib_int), lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lib.IntRing
import lib.Semi

namespace SCBLamHL

/-- pointwise equality. -/
def PEq {I : Type} (a b : I → Int) : Prop := ∀ i, a i = b i

/-- the zero vector, pointwise. -/
def Z {I : Type} (a : I → Int) : Prop := ∀ i, a i = 0

/-- homogeneous of weight e. -/
def Hom {I : Type} (wt : I → Nat) (e : Nat) (v : I → Int) : Prop := ∀ i, (wt i = e → False) → v i = 0

/-- an additive operator respecting pointwise equality. -/
structure Lin {I : Type} (F : (I → Int) → I → Int) : Prop where
  ext : ∀ a b, PEq a b → PEq (F a) (F b)
  sub : ∀ a b i, F (fun j => a j - b j) i = F a i - F b i

theorem sub_self' (x : Int) : x - x = 0 := by lib_int

theorem sub_zero' (x : Int) : x - 0 = x := by lib_int

theorem zero_map {I : Type} (F : (I → Int) → I → Int) (hF : Lin F) (v : I → Int) (hv : Z v) : Z (F v) := fun i => by
  have e1 : PEq v (fun j => v j - v j) := fun j => by
    show v j = v j - v j
    rw [sub_self' (v j)]
    exact hv j
  rw [hF.ext _ _ e1 i, hF.sub v v i, sub_self']

/-- L^k. -/
def it {I : Type} (L : (I → Int) → I → Int) : Nat → (I → Int) → I → Int
  | 0, v => v
  | k + 1, v => L (it L k v)

theorem it_ext {I : Type} (L : (I → Int) → I → Int) (hL : Lin L) :
    ∀ k (a b : I → Int), PEq a b → PEq (it L k a) (it L k b)
  | 0, _, _, h => h
  | k + 1, a, b, h => hL.ext _ _ (it_ext L hL k a b h)

theorem it_sub {I : Type} (L : (I → Int) → I → Int) (hL : Lin L) :
    ∀ k (a b : I → Int), PEq (it L k (fun j => a j - b j)) (fun j => it L k a j - it L k b j)
  | 0, _, _ => fun _ => rfl
  | k + 1, a, b => fun i => by
    show L (it L k (fun j => a j - b j)) i = L (it L k a) i - L (it L k b) i
    rw [hL.ext _ _ (it_sub L hL k a b) i]
    exact hL.sub _ _ i

theorem it_comm {I : Type} (L D : (I → Int) → I → Int) (hL : Lin L) (hc : ∀ v, PEq (D (L v)) (L (D v))) :
    ∀ k (v : I → Int), PEq (it L k (D v)) (D (it L k v))
  | 0, _ => fun _ => rfl
  | k + 1, v => fun i => by
    show L (it L k (D v)) i = D (L (it L k v)) i
    rw [hL.ext _ _ (it_comm L D hL hc k v) i]
    exact (hc (it L k v) i).symm

theorem it_L {I : Type} (L : (I → Int) → I → Int) (hL : Lin L) : ∀ k (x : I → Int), PEq (it L k (L x)) (it L (k + 1) x)
  | 0, _ => fun _ => rfl
  | k + 1, x => fun i => hL.ext _ _ (it_L L hL k x) i

theorem hom_sub {I : Type} (wt : I → Nat) (e : Nat) (a b : I → Int) (ha : Hom wt e a) (hb : Hom wt e b) :
    Hom wt e (fun j => a j - b j) := fun i hi => by
  show a i - b i = 0
  rw [ha i hi, hb i hi]
  exact sub_self' 0

theorem hom_tr {I : Type} (wt : I → Nat) (e e' : Nat) (v : I → Int) (h : e = e') (hv : Hom wt e v) : Hom wt e' v :=
  h ▸ hv

theorem it_hom {I : Type} (wt : I → Nat) (L : (I → Int) → I → Int)
    (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v)) :
    ∀ k e (v : I → Int), Hom wt e v → Hom wt (e + k + k) (it L k v)
  | 0, _, _, h => h
  | k + 1, e, v, h => hom_tr wt _ _ _ (by lib_nat : e + k + k + 2 = e + (k + 1) + (k + 1)) (hLw _ _ (it_hom wt L hLw k e v h))

theorem le_dest (a b : Nat) (h : a ≤ b) : Exists fun c : Nat => c + a = b := by
  induction h with
  | refl => exact ⟨0, Nat.zero_add a⟩
  | step _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, by rw [← hc]; lib_nat⟩

theorem le_cancel_r : ∀ N a b : Nat, a + N ≤ b + N → a ≤ b
  | 0, _, _, h => h
  | N + 1, a, b, h => le_cancel_r N a b (Nat.le_of_succ_le_succ h)

/-- **a weight −2 operator commuting with L kills every homogeneous vector of weight below n (hard Lefschetz).** -/
theorem kill {I : Type} (wt : I → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N) (L D : (I → Int) → I → Int)
    (hL : Lin L) (hD : Lin D) (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (hDw : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (D v))
    (hD0 : ∀ v : I → Int, Hom wt 0 v → Z (D v)) (hD1 : ∀ v : I → Int, Hom wt 1 v → Z (D v))
    (hc : ∀ v, PEq (D (L v)) (L (D v)))
    (inj : ∀ m k, m + k = N → ∀ v : I → Int, Hom wt m v → Z (it L k v) → Z v)
    (surj : ∀ m k, m + k = N → ∀ y : I → Int, Hom wt (m + k + k) y →
      Exists fun u : I → Int => Hom wt m u ∧ PEq (it L k u) y) :
    ∀ n e, e < n → ∀ v : I → Int, Hom wt e v → Z (D v)
  | 0, _, he, _, _ => nomatch he
  | n + 1, e, he, v, hv => by
    cases e with
    | zero => exact hD0 v hv
    | succ e1 =>
      cases e1 with
      | zero => exact hD1 v hv
      | succ e2 =>
        have hlt : e2 < n := Nat.le_trans (Nat.le_succ (e2 + 1)) (Nat.le_of_succ_le_succ he)
        have hIH := kill wt N hbd L D hL hD hLw hDw hD0 hD1 hc inj surj n e2 hlt
        cases Nat.lt_or_ge N (e2 + 1 + 1) with
        | inl hB =>
          cases Nat.lt_or_ge (N + N) (e2 + 1 + 1) with
          | inl big =>
            exact zero_map D hD v (fun i => hv i (fun h => Nat.lt_irrefl _
              (Nat.lt_of_le_of_lt (show e2 + 1 + 1 ≤ N + N from h ▸ hbd i) big)))
          | inr le2 =>
            obtain ⟨c, hc1⟩ := le_dest (N + 1) (e2 + 1 + 1) hB
            have h1 : c + 1 + N ≤ N + N := by
              rw [(by lib_nat : c + 1 + N = c + (N + 1)), hc1]
              exact le2
            obtain ⟨m, hm⟩ := le_dest (c + 1) N (le_cancel_r N _ _ h1)
            have hw0 : m + (c + 1) + (c + 1) = N + (c + 1) := by rw [hm]
            have hw : m + (c + 1) + (c + 1) = e2 + 1 + 1 :=
              hw0.trans ((by lib_nat : N + (c + 1) = c + (N + 1)).trans hc1)
            have hmc : m + c + c = e2 :=
              Nat.succ.inj (Nat.succ.inj ((by lib_nat : m + c + c + 1 + 1 = m + (c + 1) + (c + 1)).trans hw))
            obtain ⟨u, hu, hpu⟩ := surj m (c + 1) hm v (hom_tr wt _ _ v hw.symm hv)
            have hz1 : Z (D (it L c u)) := hIH _ (hom_tr wt _ _ _ hmc (it_hom wt L hLw c m u hu))
            have hz2 : Z (L (D (it L c u))) := zero_map L hL _ hz1
            exact fun i => by
              rw [hD.ext _ _ (fun j => (hpu j).symm) i]
              exact (hc (it L c u) i).trans (hz2 i)
        | inr hA =>
          obtain ⟨n0, hn0⟩ := le_dest (e2 + 1 + 1) N hA
          have hN : e2 + (n0 + 1 + 1) = N := (by lib_nat : e2 + (n0 + 1 + 1) = n0 + (e2 + 1 + 1)).trans hn0
          obtain ⟨u, hu, hpu⟩ := surj e2 (n0 + 1 + 1) hN (it L (n0 + 1) v)
            (hom_tr wt _ _ _ (by lib_nat : e2 + 1 + 1 + (n0 + 1) + (n0 + 1) = e2 + (n0 + 1 + 1) + (n0 + 1 + 1))
              (it_hom wt L hLw (n0 + 1) (e2 + 1 + 1) v hv))
          have hv' : Hom wt (e2 + 1 + 1) (fun j => v j - L u j) := hom_sub wt _ v (L u) hv (hLw e2 u hu)
          have hzLu : Z (D (L u)) := fun i => (hc u i).trans (zero_map L hL _ (hIH u hu) i)
          have hit : Z (it L (n0 + 1) (fun j => v j - L u j)) := fun i => by
            rw [it_sub L hL (n0 + 1) v (L u) i]
            show it L (n0 + 1) v i - it L (n0 + 1) (L u) i = 0
            rw [it_L L hL (n0 + 1) u i, hpu i]
            exact sub_self' _
          have hzDv' : Z (D (fun j => v j - L u j)) :=
            inj e2 (n0 + 1 + 1) hN _ (hDw e2 _ hv') (fun i => by
              show L (it L (n0 + 1) (D (fun j => v j - L u j))) i = 0
              rw [hL.ext _ _ (it_comm L D hL hc (n0 + 1) _) i]
              exact zero_map L hL _ (zero_map D hD _ hit) i)
          exact fun i => by
            have e := hD.sub v (L u) i
            rw [hzDv' i, hzLu i] at e
            exact (e.trans (sub_zero' _)).symm

/-- **every homogeneous vector is killed.** -/
theorem kill_all {I : Type} (wt : I → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N) (L D : (I → Int) → I → Int)
    (hL : Lin L) (hD : Lin D) (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (hDw : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (D v))
    (hD0 : ∀ v : I → Int, Hom wt 0 v → Z (D v)) (hD1 : ∀ v : I → Int, Hom wt 1 v → Z (D v))
    (hc : ∀ v, PEq (D (L v)) (L (D v)))
    (inj : ∀ m k, m + k = N → ∀ v : I → Int, Hom wt m v → Z (it L k v) → Z v)
    (surj : ∀ m k, m + k = N → ∀ y : I → Int, Hom wt (m + k + k) y →
      Exists fun u : I → Int => Hom wt m u ∧ PEq (it L k u) y)
    (e : Nat) (v : I → Int) (hv : Hom wt e v) : Z (D v) :=
  kill wt N hbd L D hL hD hLw hDw hD0 hD1 hc inj surj (e + 1) e (Nat.lt_succ_self e) v hv

/-- **Λ is unique under hard Lefschetz**: two weight −2 operators with the same [L, Λ] agree on homogeneous vectors. -/
theorem lam_unique_hl {I : Type} (wt : I → Nat) (N : Nat) (hbd : ∀ i, wt i ≤ N + N) (L Λ1 Λ2 H : (I → Int) → I → Int)
    (hL : Lin L) (h1 : Lin Λ1) (h2 : Lin Λ2) (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (hw1 : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ1 v))
    (hw2 : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ2 v))
    (h01 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ1 v))
    (h02 : ∀ v : I → Int, (Hom wt 0 v ∨ Hom wt 1 v) → Z (Λ2 v))
    (hc1 : ∀ v i, L (Λ1 v) i - Λ1 (L v) i = H v i) (hc2 : ∀ v i, L (Λ2 v) i - Λ2 (L v) i = H v i)
    (inj : ∀ m k, m + k = N → ∀ v : I → Int, Hom wt m v → Z (it L k v) → Z v)
    (surj : ∀ m k, m + k = N → ∀ y : I → Int, Hom wt (m + k + k) y →
      Exists fun u : I → Int => Hom wt m u ∧ PEq (it L k u) y)
    (e : Nat) (v : I → Int) (hv : Hom wt e v) : PEq (Λ1 v) (Λ2 v) := by
  have hD : Lin (fun x i => Λ1 x i - Λ2 x i) :=
    ⟨fun a b h i => by
      show Λ1 a i - Λ2 a i = Λ1 b i - Λ2 b i
      rw [h1.ext a b h i, h2.ext a b h i],
     fun a b i => by
      show Λ1 (fun j => a j - b j) i - Λ2 (fun j => a j - b j) i = (Λ1 a i - Λ2 a i) - (Λ1 b i - Λ2 b i)
      rw [h1.sub a b i, h2.sub a b i]
      lib_int⟩
  have hz := kill_all wt N hbd L (fun x i => Λ1 x i - Λ2 x i) hL hD hLw
    (fun e x hx => hom_sub wt e _ _ (hw1 e x hx) (hw2 e x hx))
    (fun x hx i => by
      show Λ1 x i - Λ2 x i = 0
      rw [h01 x (Or.inl hx) i, h02 x (Or.inl hx) i]
      exact sub_self' 0)
    (fun x hx i => by
      show Λ1 x i - Λ2 x i = 0
      rw [h01 x (Or.inr hx) i, h02 x (Or.inr hx) i]
      exact sub_self' 0)
    (fun x i => by
      show Λ1 (L x) i - Λ2 (L x) i = L (fun j => Λ1 x j - Λ2 x j) i
      rw [hL.sub (Λ1 x) (Λ2 x) i]
      have a1 := hc1 x i
      have a2 := hc2 x i
      have e1 : Λ1 (L x) i = L (Λ1 x) i - H x i := by rw [← a1]; lib_int
      have e2 : Λ2 (L x) i = L (Λ2 x) i - H x i := by rw [← a2]; lib_int
      rw [e1, e2]
      lib_int)
    inj surj e v hv
  intro i
  have this : Λ1 v i - Λ2 v i = 0 := hz i
  have e3 : Λ1 v i = (Λ1 v i - Λ2 v i) + Λ2 v i := by lib_int
  rw [e3, this]
  lib_int

end SCBLamHL

#print axioms SCBLamHL.PEq
#print axioms SCBLamHL.Z
#print axioms SCBLamHL.Hom
#print axioms SCBLamHL.Lin
#print axioms SCBLamHL.sub_self'
#print axioms SCBLamHL.sub_zero'
#print axioms SCBLamHL.zero_map
#print axioms SCBLamHL.it
#print axioms SCBLamHL.it_ext
#print axioms SCBLamHL.it_sub
#print axioms SCBLamHL.it_comm
#print axioms SCBLamHL.it_L
#print axioms SCBLamHL.hom_sub
#print axioms SCBLamHL.hom_tr
#print axioms SCBLamHL.it_hom
#print axioms SCBLamHL.le_dest
#print axioms SCBLamHL.le_cancel_r
#print axioms SCBLamHL.kill
#print axioms SCBLamHL.kill_all
#print axioms SCBLamHL.lam_unique_hl

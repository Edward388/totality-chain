/-
  ym/VolOrder — T45, G19c-1: indexing a plaquette list. nthP Pn z is the z-th plaquette;
    nthL_vec      nthL (Pn.map (vec LL)) z = vec LL (nthP Pn z)
    nthP_mem      z < #Pn ⇒ nthP Pn z ∈ Pn
    nthP_inj      Pn duplicate-free, z, z' < #Pn, nthP Pn z = nthP Pn z' ⇒ z = z'
  Lean 4 core only, no axioms.
-/
import ym.CauchyDist
import ym.Cube

namespace VolOrder

open YMChain Seeds ZdLinks ZdDegree InjCount

def nthP : List Pq → Nat → Pq
  | [], _ => ([], 0, 0)
  | p :: _, 0 => p
  | _ :: Pn, z + 1 => nthP Pn z

theorem nthL_vec (LL : List Lk) : ∀ (Pn : List Pq) (z : Nat), z < Pn.length → nthL (Pn.map (vec LL)) z = vec LL (nthP Pn z)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: Pn, z + 1, h => nthL_vec LL Pn z (Nat.lt_of_succ_lt_succ h)

theorem nthP_mem : ∀ (Pn : List Pq) (z : Nat), z < Pn.length → memL (nthP Pn z) Pn
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => Or.inl rfl
  | _ :: Pn, z + 1, h => Or.inr (nthP_mem Pn z (Nat.lt_of_succ_lt_succ h))

theorem nthP_inj : ∀ (Pn : List Pq), nodupL Pn → ∀ (z z' : Nat), z < Pn.length → z' < Pn.length →
    nthP Pn z = nthP Pn z' → z = z'
  | [], _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | p :: Pn, hnd, 0, z' + 1, _, h', e => by
    have e' : p = nthP Pn z' := e
    exact absurd (by rw [e']; exact nthP_mem Pn z' (Nat.lt_of_succ_lt_succ h')) hnd.1
  | p :: Pn, hnd, z + 1, 0, h, _, e => by
    have e' : p = nthP Pn z := e.symm
    exact absurd (by rw [e']; exact nthP_mem Pn z (Nat.lt_of_succ_lt_succ h)) hnd.1
  | _ :: Pn, hnd, z + 1, z' + 1, h, h', e =>
    congrArg Nat.succ (nthP_inj Pn hnd.2 z z' (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h') e)

/-- volumes: start from M0 and switch on y 0, y 1, … in turn -/
def Ms (M0 : List Bool) (y : Nat → Nat) : Nat → List Bool
  | 0 => M0
  | i + 1 => upd (Ms M0 y i) (y i) true

theorem Ms_len (M0 : List Bool) (y : Nat → Nat) : ∀ i, (Ms M0 y i).length = M0.length
  | 0 => rfl
  | i + 1 => by show (upd (Ms M0 y i) (y i) true).length = _; rw [len_upd, Ms_len M0 y i]

/-- an index not among y 0, …, y (i−1) keeps its initial value -/
theorem Ms_keep (M0 : List Bool) (y : Nat → Nat) (hy : ∀ j, y j < M0.length) (z : Nat) :
    ∀ i, (∀ j, j < i → y j ≠ z) → nthB (Ms M0 y i) z = nthB M0 z
  | 0, _ => rfl
  | i + 1, h => by
    show nthB (upd (Ms M0 y i) (y i) true) z = _
    rw [nth_upd _ _ _ _ (by rw [Ms_len]; exact hy i)]
    have hne : z ≠ y i := fun e => h i (Nat.lt_succ_self i) e.symm
    cases Nat.decEq z (y i) with
    | isTrue e => exact absurd e hne
    | isFalse ne =>
      rw [if_neg ne]
      exact Ms_keep M0 y hy z i (fun j hj => h j (Nat.lt_succ_of_lt hj))

/-- **Each added index is still switched off when it is added.** -/
theorem Ms_off (M0 : List Bool) (y : Nat → Nat) (hy : ∀ j, y j < M0.length) (n : Nat)
    (hoff : ∀ i, i < n → nthB M0 (y i) = false) (hinj : ∀ i j, i < n → j < n → y i = y j → i = j) :
    ∀ i, i < n → nthB (Ms M0 y i) (y i) = false := fun i hi => by
  rw [Ms_keep M0 y hy (y i) i (fun j hj e => Nat.ne_of_lt hj (hinj j i (Nat.lt_trans hj hi) hi e))]
  exact hoff i hi

theorem nodup_snoc : ∀ (l : List Nat) (a : Nat), nodupL l → ¬ memL a l → nodupL (l ++ [a])
  | [], _, _, _ => ⟨fun h => h, trivial⟩
  | b :: l, a, h, ha => by
    refine ⟨fun hm => ?_, nodup_snoc l a h.2 (fun hm => ha (Or.inr hm))⟩
    rcases Cube.memL_append_inv l [a] b hm with h1 | h2
    · exact h.1 h1
    · cases h2 with
      | inl e => exact ha (Or.inl e.symm)
      | inr f => exact f

theorem mem_map_rng (y : Nat → Nat) (n : Nat) (z : Nat) (h : memL z ((ShellSum.rng n).map y)) : ∃ i, i < n ∧ z = y i := by
  obtain ⟨i, hi, e⟩ := HaarFin.memL_map' y z (ShellSum.rng n) h
  exact ⟨i, ShellSum.mem_rng n i hi, e⟩

theorem map_snoc (y : Nat → Nat) : ∀ (l : List Nat) (a : Nat), (l ++ [a]).map y = l.map y ++ [y a]
  | [], _ => rfl
  | b :: l, a => by show y b :: (l ++ [a]).map y = y b :: (l.map y ++ [y a]); rw [map_snoc y l a]

/-- **Distinct indices.** -/
theorem nodup_map_rng (y : Nat → Nat) : ∀ n, (∀ i j, i < n → j < n → y i = y j → i = j) → nodupL ((ShellSum.rng n).map y)
  | 0, _ => trivial
  | n + 1, h => by
    show nodupL ((ShellSum.rng n ++ [n]).map y)
    rw [map_snoc]
    apply nodup_snoc
    · exact nodup_map_rng y n (fun i j hi hj e => h i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) e)
    · intro hm
      obtain ⟨i, hi, e⟩ := mem_map_rng y n (y n) hm
      exact Nat.ne_of_lt hi (h i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) e.symm)

end VolOrder

#print axioms VolOrder.nthL_vec
#print axioms VolOrder.nthP_inj
#print axioms VolOrder.Ms_off
#print axioms VolOrder.nodup_map_rng

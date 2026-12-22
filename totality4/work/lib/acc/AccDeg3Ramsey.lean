/-
  lib/acc/AccDeg3Ramsey.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 163 (wall W34b): an AND
  of k MOD_6 gates of degree 3 cannot compute AND_n for large n (deg3_fail). Vertices are coloured by the base-6 code
  of their linear coefficients (class pigeonhole), triples by the code of their cubic coefficients (3-uniform Ramsey
  sequence ramsey3 with a top vertex z), pairs (u, v) by the codes of the cubic coefficients at (u, v, z) and of the
  quadratic coefficients (graph Ramsey sequence and label pigeonhole). On the resulting 36 increasing variables every
  gate is symmetric and ≡ 0 (gv36). The bound is a tower in k; this extends AccDeg2Ramsey to degree 3.
    pairs_vals, pairs_of_vals, trip_of_vals, mix_lt, mix_inj, deg3_fail
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRamsey3

namespace LibAccDeg3Ramsey
open LibMod LibAccRamsey LibAccDeg2Sym LibAccDeg2Ramsey LibAccDeg3Sym LibAccRamsey3 LibAccDavBound

theorem pairs_vals (Q : Nat → Nat → Prop) : ∀ l : List Nat, Asc l → Pairs Q l →
    ∀ u v, u ∈ l → v ∈ l → u < v → Q u v
  | [], _, _, _, _, h, _, _ => nomatch h
  | a :: t, hA, hP, u, v, hu, hv, huv => by
    match u, hu, v, hv with
    | _, List.Mem.head _, _, List.Mem.head _ => exact absurd huv (Nat.lt_irrefl _)
    | _, List.Mem.head _, v, List.Mem.tail _ h => exact hP.1 v h
    | u, List.Mem.tail _ h, _, List.Mem.head _ => exact absurd (Nat.lt_trans (hA.1 u h) huv) (Nat.lt_irrefl _)
    | u, List.Mem.tail _ h, v, List.Mem.tail _ h' => exact pairs_vals Q t hA.2 hP.2 u v h h' huv

theorem pairs_of_vals (Q : Nat → Nat → Prop) : ∀ l : List Nat, Asc l →
    (∀ u v, u ∈ l → v ∈ l → u < v → Q u v) → Pairs Q l
  | [], _, _ => trivial
  | a :: t, hA, h => ⟨fun w hw => h a w (List.Mem.head _) (List.Mem.tail _ hw) (hA.1 w hw),
      pairs_of_vals Q t hA.2 (fun u v hu hv huv => h u v (List.Mem.tail _ hu) (List.Mem.tail _ hv) huv)⟩

theorem trip_of_vals (P : Nat → Nat → Nat → Prop) : ∀ l : List Nat, Asc l →
    (∀ u v w, u ∈ l → v ∈ l → w ∈ l → u < v → v < w → P u v w) → Trip P l
  | [], _, _ => trivial
  | a :: t, hA, h => ⟨pairs_of_vals (P a) t hA.2 (fun v w hv hw hvw =>
        h a v w (List.Mem.head _) (List.Mem.tail _ hv) (List.Mem.tail _ hw) (hA.1 v hv) hvw),
      trip_of_vals P t hA.2 (fun u v w hu hv hw huv hvw =>
        h u v w (List.Mem.tail _ hu) (List.Mem.tail _ hv) (List.Mem.tail _ hw) huv hvw)⟩

theorem mix_lt (M p q : Nat) (hp : p < M) (hq : q < M) : M * p + q < M * M :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ M p).symm) (Nat.mul_le_mul_left M hp))

theorem mix_inj (M p q p' q' : Nat) (hq : q < M) (hq' : q' < M) (h : M * p + q = M * p' + q') : p = p' ∧ q = q' :=
  div_unique p p' q q' hq hq' h

/-- **An AND of k degree-3 MOD_6 gates fails AND_n for large n.** -/
theorem deg3_fail (k n : Nat) (a : Nat → Nat → Nat) (b : Nat → Nat → Nat → Nat) (c3 : Nat → Nat → Nat → Nat → Nat)
    (hn : 6 ^ k * bnd (6 ^ k) 0 (B (6 ^ k * 6 ^ k) (6 ^ k * 6 ^ k * 36)) ≤ n) :
    ∃ F : List Nat, F.length = 36 ∧ (∀ v, v ∈ F → v < n) ∧ Asc F ∧
      ∀ j, j < k → md 6 (gv3 (a j) (b j) (c3 j) F) = 0 := by
  have hC : 0 < 6 ^ k := LibAccMod6Kummer.pw_pos 6 (by decide) k
  have hCE : 0 < 6 ^ k * 6 ^ k := Nat.mul_le_mul hC hC
  let vc : Nat → Nat := fun v => code 6 (fun j => a j v) k
  let col3 : Nat → Nat → Nat → Nat := fun u v w => code 6 (fun j => c3 j u v w) k
  let cb : Nat → Nat → Nat := fun u v => code 6 (fun j => b j u v) k
  have hvc : ∀ v, vc v < 6 ^ k := fun v => code_lt 6 (by decide) _ k
  have hc3 : ∀ u v w, col3 u v w < 6 ^ k := fun u v w => code_lt 6 (by decide) _ k
  have hcb : ∀ u v, cb u v < 6 ^ k := fun u v => code_lt 6 (by decide) _ k
  obtain ⟨α', _, hα⟩ := cls_ph vc (6 ^ k) (bnd (6 ^ k) 0 (B (6 ^ k * 6 ^ k) (6 ^ k * 6 ^ k * 36))) hC (up 0 n)
    (fun w _ => hvc w) (by rw [len_up]; exact hn)
  let L1 := filt vc α' (up 0 n)
  obtain ⟨seq, z, hsl, hsm, _, hsA, _, hout⟩ := ramsey3 col3 (6 ^ k) hC hc3 _ [] L1
    (asc_filt vc α' _ (asc_up n 0)) (fun _ h => nomatch h) (fun _ _ h => nomatch h) hα
  let colE : Nat → Nat → Nat := fun u v => 6 ^ k * col3 u v z + cb u v
  have hcE : ∀ u v, colE u v < 6 ^ k * 6 ^ k := fun u v => mix_lt _ _ _ (hc3 u v z) (hcb u v)
  obtain ⟨sq2, hl2, hG2, hm2⟩ := ramsey_seq colE (6 ^ k * 6 ^ k) hCE hcE (6 ^ k * 6 ^ k * 36) seq hsA
    (Nat.le_of_eq hsl.symm)
  obtain ⟨c, _, hc36⟩ := cls_phG (fun q : Nat × Nat => q.2) (6 ^ k * 6 ^ k) 36 hCE sq2 (fun q hq => (hm2 q hq).2)
    (Nat.le_of_eq hl2.symm)
  let S2 := tk 36 (filtG (fun q : Nat × Nat => q.2) c sq2)
  have hS2m : ∀ q, q ∈ S2 → q ∈ sq2 ∧ q.2 = c := fun q hq =>
    mem_filtG (fun q : Nat × Nat => q.2) c q sq2 (mem_tk q 36 _ hq)
  have hS2G : Good colE S2 := good_tk colE 36 _ (good_filtG colE _ c sq2 hG2)
  have hl : (fsts S2).length = 36 := (len_fsts S2).trans (len_tk 36 _ hc36)
  have hFs : ∀ v, v ∈ fsts S2 → v ∈ seq := fun v hv => match mem_fsts v S2 hv with
    | ⟨q, hq, he⟩ => he ▸ (hm2 q (hS2m q hq).1).1
  have hFA : Asc (fsts S2) := asc_fsts colE S2 hS2G
  have hP := pairs_fsts colE c S2 hS2G (fun q hq => (hS2m q hq).2)
  refine ⟨fsts S2, hl, fun v hv => ?_, hFA, fun j hj => ?_⟩
  · have r := mem_up v n 0 (mem_filt vc α' v _ (hsm v (hFs v hv))).1
    have e : 0 + n = n := Nat.zero_add n
    rw [← e]
    exact r.2
  · match hF : fsts S2, hl, hP, hFA with
    | [], hl', _, _ => exact Nat.noConfusion hl'
    | [_], hl', _, _ => exact Nat.noConfusion (Nat.succ.inj hl')
    | v0 :: v1 :: rest, hl', hP', hFA' =>
      have memF : ∀ v, v ∈ v0 :: v1 :: rest → v ∈ fsts S2 := fun v hv => by rw [hF]; exact hv
      have hv0 : vc v0 = α' := (mem_filt vc α' v0 _ (hsm v0 (hFs v0 (memF v0 (List.Mem.head _))))).2
      have hE : ∀ u v, u ∈ v0 :: v1 :: rest → v ∈ v0 :: v1 :: rest → u < v → colE u v = c :=
        pairs_vals (fun u v => colE u v = c) _ hFA' hP'
      have h01 := hE v0 v1 (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) (hFA'.1 v1 (List.Mem.head _))
      have dec : ∀ u v, u ∈ v0 :: v1 :: rest → v ∈ v0 :: v1 :: rest → u < v →
          col3 u v z = col3 v0 v1 z ∧ cb u v = cb v0 v1 := fun u v hu hv huv =>
        mix_inj _ _ _ _ _ (hcb u v) (hcb v0 v1) ((hE u v hu hv huv).trans h01.symm)
      apply gv36 (a j) (b j) (c3 j) (a j v0) (b j v0 v1) (c3 j v0 v1 z) (v0 :: v1 :: rest) hl'
      · intro v hv
        have hvv : vc v = α' := (mem_filt vc α' v _ (hsm v (hFs v (memF v hv)))).2
        exact code_inj 6 (by decide) _ _ k (hvv.trans hv0.symm) j hj
      · exact pairs_of_vals _ _ hFA' (fun u v hu hv huv =>
          code_inj 6 (by decide) _ _ k (dec u v hu hv huv).2 j hj)
      · exact trip_of_vals _ _ hFA' (fun u v w hu hv hw huv hvw => by
          have h3 : col3 u v w = col3 u v z := hout u v w (Or.inr (hFs u (memF u hu))) (Or.inr (hFs v (memF v hv)))
            (hFs w (memF w hw)) huv hvw
          exact code_inj 6 (by decide) _ _ k (h3.trans (dec u v hu hv huv).1) j hj)

end LibAccDeg3Ramsey

#print axioms LibAccDeg3Ramsey.pairs_vals
#print axioms LibAccDeg3Ramsey.pairs_of_vals
#print axioms LibAccDeg3Ramsey.trip_of_vals
#print axioms LibAccDeg3Ramsey.mix_lt
#print axioms LibAccDeg3Ramsey.mix_inj
#print axioms LibAccDeg3Ramsey.deg3_fail

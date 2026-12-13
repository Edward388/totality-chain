/-
  T330 piece 1448. found/Pnp1448 -- the J scan of one item (route (a)-2, PNP_MAP note 91 progress
  95, (J2)): jstep of Pnp1447 repeated while the look-ahead is below the item's block number.
  jscan: from JSt with look-ahead idx and rem entries left, the scan either rejects, and then some
  entry idx' >= idx has the value of the block number, or it finishes at Le, and then for some
  idx' >= idx every entry from idx to below idx' is below the block number and either the state is
  JSt at idx' (same total) with the look-ahead above the block number, or the flag is dropped, idx'
  is the last entry (idx + rem) and it is below the block number too. Registers outside the area
  R2 .. R2 + 91 other than Jv, Jn are kept, and so is R + 23.

  jscan.
    * jscan.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1447

namespace Found.Pnp1448

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1289 (hcd')
open Found.Pnp1446 (jE)
open Found.Pnp1447 (JSt JStepAt jstep)

theorem jscan (xs : List (List Bool)) (q : List IIns) (s0 k R R2 Jv Jn Le Nn s1 c1 oc s3 s4 s5 s6 : Nat)
    (he : JStepAt q s0 k R R2 Jv Jn Le Nn s1 c1 oc s3 s4 s5 s6)
    (hJv : Jv < R2 \/ R2 + 92 <= Jv) (hJn : Jn < R2 \/ R2 + 92 <= Jn) (hvn : Nat.beq Jv Jn = false)
    (hRR : forall c, c < 92 -> Nat.beq (R + 23) (R2 + c) = false) (hRn : Nat.beq (R + 23) Jn = false)
    (hRv : Nat.beq (R + 23) Jv = false) (W P : Nat) (jv : List Bool) :
    forall (rem idx : Nat) (x : Nat -> List Bool), JSt xs k R2 W Jv Jn x P idx rem -> x (R + 23) = jv ->
    Exists fun N => Exists fun y =>
      (IRuns xs q N s0 x Nn y /\ Exists fun i => idx <= i /\ binV (jE xs k P W i) = binV jv) \/
      (IRuns xs q N s0 x Le y /\ Exists fun i' => idx <= i' /\
        (forall i, idx <= i -> i < i' -> binV (jE xs k P W i) < binV jv) /\
        ((Exists fun r' => i' + r' = idx + rem /\ JSt xs k R2 W Jv Jn y P i' r' /\ binV jv < binV (jE xs k P W i')) \/
          (y Jv = [] /\ i' = idx + rem /\ binV (jE xs k P W i') < binV jv)) /\
        y (R + 23) = jv /\
        forall i, (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jn = false -> Nat.beq i Jv = false -> y i = x i)
  | 0, idx, x, st, x23 => by
    obtain ⟨N1, y1, r1⟩ := jstep xs q s0 k R R2 Jv Jn Le Nn s1 c1 oc s3 s4 s5 s6 he hJv hJn hvn hRR hRn W P idx 0 jv x st x23
    cases r1 with
    | inl A =>
      obtain ⟨R1, gt, same⟩ := A
      refine ⟨N1, y1, Or.inr ⟨R1, idx, Nat.le_refl idx, fun i a b => absurd (Nat.lt_of_le_of_lt a b) (Nat.lt_irrefl _),
        Or.inl ⟨0, rfl, ?_, gt⟩, (same _).trans x23, fun i _ _ _ => same i⟩⟩
      exact ⟨(same _).trans st.v, (same _).trans st.c, (same _).trans st.n, (same _).trans st.g0, (same _).trans st.g1,
        (same _).trans st.g2, by rw [same]; exact st.g3, (same _).trans st.g4, (same _).trans st.z19,
        (same _).trans st.z20, (same _).trans st.z21⟩
    | inr B =>
      cases B with
      | inl Bn =>
        obtain ⟨R1, eq⟩ := Bn
        exact ⟨N1, y1, Or.inl ⟨R1, idx, Nat.le_refl idx, eq⟩⟩
      | inr C =>
        cases C with
        | inl Cd =>
          obtain ⟨R1, lt, h0, yv, fr⟩ := Cd
          refine ⟨N1, y1, Or.inr ⟨R1, idx, Nat.le_refl idx, fun i a b => absurd (Nat.lt_of_le_of_lt a b) (Nat.lt_irrefl _),
            Or.inr ⟨yv, by rw [h0, Nat.add_zero], lt⟩, ?_, fun i _ _ hv => fr i hv⟩⟩
          exact (fr _ hRv).trans x23
        | inr D =>
          obtain ⟨r, hr, _⟩ := D
          exact absurd hr (fun h => Nat.noConfusion h)
  | m + 1, idx, x, st, x23 => by
    obtain ⟨N1, y1, r1⟩ := jstep xs q s0 k R R2 Jv Jn Le Nn s1 c1 oc s3 s4 s5 s6 he hJv hJn hvn hRR hRn W P idx (m + 1) jv x st x23
    cases r1 with
    | inl A =>
      obtain ⟨R1, gt, same⟩ := A
      refine ⟨N1, y1, Or.inr ⟨R1, idx, Nat.le_refl idx, fun i a b => absurd (Nat.lt_of_le_of_lt a b) (Nat.lt_irrefl _),
        Or.inl ⟨m + 1, rfl, ?_, gt⟩, (same _).trans x23, fun i _ _ _ => same i⟩⟩
      exact ⟨(same _).trans st.v, (same _).trans st.c, (same _).trans st.n, (same _).trans st.g0, (same _).trans st.g1,
        (same _).trans st.g2, by rw [same]; exact st.g3, (same _).trans st.g4, (same _).trans st.z19,
        (same _).trans st.z20, (same _).trans st.z21⟩
    | inr B =>
      cases B with
      | inl Bn =>
        obtain ⟨R1, eq⟩ := Bn
        exact ⟨N1, y1, Or.inl ⟨R1, idx, Nat.le_refl idx, eq⟩⟩
      | inr C =>
        cases C with
        | inl Cd =>
          obtain ⟨R1, lt, h0, yv, fr⟩ := Cd
          refine ⟨N1, y1, Or.inr ⟨R1, idx, Nat.le_refl idx, fun i a b => absurd (Nat.lt_of_le_of_lt a b) (Nat.lt_irrefl _),
            Or.inr ⟨yv, by rw [h0, Nat.add_zero], lt⟩, ?_, fun i _ _ hv => fr i hv⟩⟩
          exact (fr _ hRv).trans x23
        | inr D =>
          obtain ⟨r, hr, R1, lt, st1, y23, fr⟩ := D
          have hmr : m = r := Nat.succ.inj hr
          rw [<- hmr] at st1
          obtain ⟨N2, y2, r2⟩ := jscan xs q s0 k R R2 Jv Jn Le Nn s1 c1 oc s3 s4 s5 s6 he hJv hJn hvn hRR hRn hRv W P jv
            m (idx + 1) y1 st1 y23
          cases r2 with
          | inl F =>
            obtain ⟨R2', i, hi, eq⟩ := F
            exact ⟨_, y2, Or.inl ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2', i, Nat.le_of_succ_le hi, eq⟩⟩
          | inr G =>
            obtain ⟨R2', i', hi', below, fin, y23', fr2⟩ := G
            have e : idx + 1 + m = idx + (m + 1) := by lib_nat
            refine ⟨_, y2, Or.inr ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2', i', Nat.le_of_succ_le hi', fun i a b => ?_, ?_, y23',
              fun i a b c => (fr2 i a b c).trans (fr i a b)⟩⟩
            · cases Nat.lt_or_ge i (idx + 1) with
              | inl h1 =>
                have hi : i = idx := Nat.le_antisymm (Nat.le_of_lt_succ h1) a
                rw [hi]; exact lt
              | inr h1 => exact below i h1 b
            · cases fin with
              | inl F1 =>
                obtain ⟨r', e1, st2, gt⟩ := F1
                exact Or.inl ⟨r', e1.trans e, st2, gt⟩
              | inr F2 =>
                obtain ⟨yv, e2, lt2⟩ := F2
                exact Or.inr ⟨yv, e2.trans e, lt2⟩

end Found.Pnp1448

#print axioms Found.Pnp1448.jscan

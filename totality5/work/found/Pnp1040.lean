/-
  T330 piece 1040. found/Pnp1040 -- the format test of any record within a step bound (route (a)-2,
  route R1, the time count (viii): Pnp955 body_any with the bounds of Pnp1037 and Pnp1039; a
  record that is not good makes the body reach Bad within cF w c steps, whether it is malformed or
  cut short by the end of the string).

  cF_two, cF_one, end0_le, end1_le: the arithmetic. body_anyB: either the record is good, or the
  body reaches Bad within cF w c steps.
    * cF_two, cF_one, end0_le, end1_le, body_anyB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1037
import found.Pnp1039
import found.Pnp955

namespace Found.Pnp1040

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (lead)
open Found.Pnp810 (trs)
open Found.Pnp850 (dup_run)
open Found.Pnp946 (okP)
open Found.Pnp948 (FldG PairG RecG FInv FmtBodyAt Dst)
open Found.Pnp955 (End0 End1 shape_any)
open Found.Pnp1037 (cF rec_end)
open Found.Pnp1036 (sm)

theorem cF_two (w c N2 N3 : Nat) (h2 : N2 <= (w + 1) * (c + 3)) (h3 : N3 <= 2 * c + 2) :
    7 * w + 2 + N2 + N3 <= cF w c := Nat.add_le_add (Nat.add_le_add_left h2 _) h3

theorem cF_one (w c N2 : Nat) (h2 : N2 <= (w + 1) * (c + 3)) : 7 * w + 2 + N2 <= cF w c :=
  Nat.le_trans (Nat.add_le_add_left h2 _) (Nat.le_add_right _ _)

theorem end0_le (w c d : Nat) (hd : d + 1 <= w) : d * (c + 3) + 2 <= (w + 1) * (c + 3) := by
  refine Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_left 3 c)) _) ?_
  rw [← sm]
  exact Nat.mul_le_mul_right _ (Nat.le_trans hd (Nat.le_succ w))

theorem end1_le (w c d e : Nat) (hd : d + e + 2 <= w) :
    d * (c + 3) + (2 + (e + 1) * (c + 3)) <= (w + 1) * (c + 3) := by
  have eq : d * (c + 3) + (2 + (e + 1) * (c + 3)) = (d + e + 1) * (c + 3) + 2 := by lib_nat
  rw [eq]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_left 3 c)) _) ?_
  rw [← sm]
  exact Nat.mul_le_mul_right _ (Nat.le_trans hd (Nat.le_succ w))

theorem body_anyB (P c : Nat) (hI : forall l, binV l < P -> 6 * lead l + 3 <= c)
    (xs : List (List Bool)) (q : List IIns) (o k i t W a c' Bad w s : Nat)
    (h : FmtBodyAt q o k i t W a c' Bad) (D : Dst i t W a c') (x : Nat -> List Bool)
    (hI' : FInv i t W a c' w s x) (hp : (s + 1) * (w + 2) <= P) :
    RecG xs k w s \/ Exists fun N => Exists fun y => N <= cF w c /\ IRuns xs q N o x Bad y := by
  have hI0 := hI'
  have hp0 := hp
  rw [rec_end] at hp
  obtain ⟨hx, ht, hW, ha, hc⟩ := hI'
  obtain ⟨y1, R1, _, W1, _, k1⟩ := dup_run xs q o a W c' h.dp D.aW D.ac D.Wc w x ha hc
  have y1i : y1 i = x i := k1 i D.ia D.d3.iW D.ic
  have y1t : y1 t = x t := k1 t D.ta D.d3.tW D.tc
  have y1W : y1 W = trs w := by rw [W1, hW, Found.Pnp785.app_nil']
  have y1x : binV (y1 i) = s * (w + 2) := by rw [y1i, hx]
  have y1t' : y1 t = [] := by rw [y1t, ht]
  rcases shape_any xs k (s * (w + 2)) w with hF | hB | hE0 | hE1
  · obtain ⟨n, m, hnm, ho, hz⟩ := hF
    have hP2 : s * (w + 2) + n + m <= P := by rw [Nat.add_assoc, hnm]; exact Nat.le_trans (Nat.le_add_right _ 2) hp
    cases ea : strAt xs k (s * (w + 2) + w) with
    | none =>
      obtain ⟨N2, y2, b2, R2, i2, t2, _, _⟩ := Found.Pnp1036.ones_okB xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 P c hI
        m n (s * (w + 2)) y1 y1x y1t' (by rw [y1W, hnm]) ho hz hP2
      obtain ⟨N3, y3, b3, R3⟩ := Found.Pnp1039.outchk_end0B xs q (o + 26) k i t Bad h.oc (s * (w + 2) + w) ea y2
        (by rw [i2, Nat.add_assoc, hnm])
      exact Or.inr ⟨7 * w + 2 + N2 + N3, y3, cF_two w c N2 N3 (by rw [hnm] at b2; exact b2)
        (Nat.le_trans b3 (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 (2 * c)))),
        iruns_seq xs q _ _ _ _ _ x y2 y3 (iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2) R3⟩
    | some a' =>
      cases eb : strAt xs k (s * (w + 2) + w + 1) with
      | none =>
        obtain ⟨N2, y2, b2, R2, i2, t2, _, _⟩ := Found.Pnp1036.ones_okB xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 P c hI
          m n (s * (w + 2)) y1 y1x y1t' (by rw [y1W, hnm]) ho hz hP2
        obtain ⟨N3, y3, b3, R3⟩ := Found.Pnp1039.outchk_end1B P c hI xs q (o + 26) k i t Bad h.oc D.d3.it
          (s * (w + 2) + w) a' ea eb y2 (by rw [i2, Nat.add_assoc, hnm]) t2 (Nat.le_trans (Nat.le_succ _) hp)
        exact Or.inr ⟨7 * w + 2 + N2 + N3, y3, cF_two w c N2 N3 (by rw [hnm] at b2; exact b2)
          (Nat.le_trans b3 (Nat.le_trans (Nat.le_of_eq (Nat.add_comm c 2)) (Nat.le_trans (Nat.add_le_add_left
            (Nat.le_trans (Nat.le_add_left c c) (Nat.le_of_eq (by lib_nat))) 2) (Nat.le_of_eq (Nat.add_comm 2 _))))),
          iruns_seq xs q _ _ _ _ _ x y2 y3 (iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2) R3⟩
      | some b' =>
        cases eo : okP a' b' with
        | true => exact Or.inl ⟨⟨n, m, hnm, ho, hz⟩, a', b', ea, eb, eo⟩
        | false =>
          cases a' with
          | true => exact Bool.noConfusion eo
          | false =>
            cases b' with
            | false => exact Bool.noConfusion eo
            | true =>
              exact Or.inr (Found.Pnp1037.fbody_badB P c hI xs q o k i t W a c' Bad w s h D x hI0
                (Or.inr ⟨⟨n, m, hnm, ho, hz⟩, ea, eb⟩) hp0)
  · exact Or.inr (Found.Pnp1037.fbody_badB P c hI xs q o k i t W a c' Bad w s h D x hI0 (Or.inl hB) hp0)
  · obtain ⟨d, s', hs, h1, h2⟩ := hE0
    have hd : d + 1 <= w := by rw [← hs]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le s')) d
    obtain ⟨N2, y2, b2, R2⟩ := Found.Pnp1039.fld_end0B xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 P c hI s' d
      (s * (w + 2)) y1 y1x y1t' (by rw [y1W, hs]) h1 h2
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_succ d) hd) _) (Nat.le_trans (Nat.le_add_right _ 2) hp))
    exact Or.inr ⟨7 * w + 2 + N2, y2, cF_one w c N2 (Nat.le_trans b2 (end0_le w c d hd)),
      iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2⟩
  · obtain ⟨d, e, s', hs, h1, h2, h3, h4⟩ := hE1
    have hd : d + e + 2 <= w := by
      rw [← hs]; exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_left (Nat.le_add_right (e + 2) s') d)
    have hq : s * (w + 2) + d + 1 + e <= P := by
      refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_add_right _ 2) hp)
      rw [show s * (w + 2) + d + 1 + e = s * (w + 2) + (d + e + 1) by lib_nat]
      exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ _) hd) _
    obtain ⟨N2, y2, b2, R2⟩ := Found.Pnp1039.fld_end1B xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 P c hI e s' d
      (s * (w + 2)) y1 y1x y1t' (by rw [y1W, hs]) h1 h2 h3 h4 hq
    exact Or.inr ⟨7 * w + 2 + N2, y2, cF_one w c N2 (Nat.le_trans b2 (end1_le w c d e hd)),
      iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2⟩

end Found.Pnp1040

#print axioms Found.Pnp1040.cF_two
#print axioms Found.Pnp1040.cF_one
#print axioms Found.Pnp1040.end0_le
#print axioms Found.Pnp1040.end1_le
#print axioms Found.Pnp1040.body_anyB

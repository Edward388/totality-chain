/-
  T330 piece 955. found/Pnp955 -- the format loop on any string (route (a)-2, route R1: with the
  reads past the end going to Bad, every record is either good or makes the body reach Bad, without
  assuming that the string is long enough; so the format loop of Pnp951 reaches Done with every
  record good, or Bad, on every certificate string).

  shape_any: the bits at p, ..., p + w - 1 are ones then zeros (FldG), or a one follows a zero
  (BadF), or the string ends after some ones (End0) or after some ones, a zero and zeros (End1).
  body_any: from FInv s, record s is good or the body reaches Bad. fmt_any: the format loop reaches
  Done with LInv x0 T and every record good, or reaches Bad.
    * End0, End1; shape_any, body_any, fmt_any.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp951
import found.Pnp954

namespace Found.Pnp955

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_pop_nil)
open Found.Pnp810 (trs)
open Found.Pnp850 (dup_run)
open Found.Pnp904 (pop_one)
open Found.Pnp946 (okP outchk_bad)
open Found.Pnp948 (FldG PairG RecG FInv FmtBodyAt Dst fbody_ok)
open Found.Pnp949 (BadF fbody_bad)
open Found.Pnp951 (FmtLoopAt KDst LInv linv_upd)
open Found.Pnp954 (fld_end0 fld_end1 outchk_end0 outchk_end1)

def End0 (xs : List (List Bool)) (k p w : Nat) : Prop :=
  Exists fun d => Exists fun s => d + (s + 1) = w /\ (forall j, j < d -> strAt xs k (p + j) = some true) /\
    strAt xs k (p + d) = none

def End1 (xs : List (List Bool)) (k p w : Nat) : Prop :=
  Exists fun d => Exists fun e => Exists fun s => d + (e + 2 + s) = w /\
    (forall j, j < d -> strAt xs k (p + j) = some true) /\ strAt xs k (p + d) = some false /\
    (forall j, j < e -> strAt xs k (p + d + 1 + j) = some false) /\ strAt xs k (p + d + 1 + e) = none

theorem shape_any (xs : List (List Bool)) (k p : Nat) : forall w : Nat,
    FldG xs k p w \/ BadF xs k p w \/ End0 xs k p w \/ End1 xs k p w
  | 0 => Or.inl ⟨0, 0, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | w + 1 => by
    rcases shape_any xs k p w with hF | hB | hE0 | hE1
    · obtain ⟨n, m, hnm, ho, hz⟩ := hF
      cases eb : strAt xs k (p + w) with
      | none =>
        cases m with
        | zero =>
          refine Or.inr (Or.inr (Or.inl ⟨n, 0, by rw [← hnm], ho, ?_⟩))
          rw [show n = w by rw [← hnm]; rfl]; exact eb
        | succ m =>
          refine Or.inr (Or.inr (Or.inr ⟨n, m, 0, by rw [← hnm]; lib_nat, ho, ?_, fun j hj => ?_, ?_⟩))
          · have := hz 0 (Nat.zero_lt_succ m)
            rw [Nat.add_zero] at this; exact this
          · have := hz (j + 1) (Nat.succ_lt_succ hj)
            rw [show p + n + 1 + j = p + n + (j + 1) by lib_nat]; exact this
          · rw [show p + n + 1 + m = p + w by rw [← hnm]; lib_nat]; exact eb
      | some b =>
        cases m with
        | zero =>
          cases b with
          | true =>
            refine Or.inl ⟨n + 1, 0, by rw [← hnm], fun e he => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
            cases Nat.lt_or_ge e n with
            | inl lt => exact ho e lt
            | inr ge =>
              have en : e = n := Nat.le_antisymm (Nat.le_of_lt_succ he) ge
              rw [en, show n = w by rw [← hnm]; rfl]; exact eb
          | false =>
            refine Or.inl ⟨n, 1, by rw [← hnm], ho, fun e he => ?_⟩
            have e0 : e = 0 := Nat.le_antisymm (Nat.le_of_lt_succ he) (Nat.zero_le _)
            rw [e0, show p + n + 0 = p + w by rw [← hnm]; rfl]; exact eb
        | succ m =>
          cases b with
          | false =>
            refine Or.inl ⟨n, m + 2, by rw [← hnm]; lib_nat, ho, fun e he => ?_⟩
            cases Nat.lt_or_ge e (m + 1) with
            | inl lt => exact hz e lt
            | inr ge =>
              have em : e = m + 1 := Nat.le_antisymm (Nat.le_of_lt_succ he) ge
              rw [em, show p + n + (m + 1) = p + w by rw [← hnm, Nat.add_assoc]]; exact eb
          | true =>
            refine Or.inr (Or.inl ⟨n, m, 0, by rw [← hnm]; lib_nat, ho, ?_, fun j hj => ?_, ?_⟩)
            · have := hz 0 (Nat.zero_lt_succ m)
              rw [Nat.add_zero] at this; exact this
            · have := hz (j + 1) (Nat.succ_lt_succ hj)
              rw [show p + n + 1 + j = p + n + (j + 1) by lib_nat]; exact this
            · rw [show p + n + 1 + m = p + w by rw [← hnm]; lib_nat]; exact eb
    · obtain ⟨d, e, s, hs, h1, h2, h3, h4⟩ := hB
      exact Or.inr (Or.inl ⟨d, e, s + 1, by rw [← hs]; lib_nat, h1, h2, h3, h4⟩)
    · obtain ⟨d, s, hs, h1, h2⟩ := hE0
      exact Or.inr (Or.inr (Or.inl ⟨d, s + 1, by rw [← hs]; lib_nat, h1, h2⟩))
    · obtain ⟨d, e, s, hs, h1, h2, h3, h4⟩ := hE1
      exact Or.inr (Or.inr (Or.inr ⟨d, e, s + 1, by rw [← hs]; lib_nat, h1, h2, h3, h4⟩))

theorem body_any (xs : List (List Bool)) (q : List IIns) (o k i t W a c Bad w s : Nat)
    (h : FmtBodyAt q o k i t W a c Bad) (D : Dst i t W a c) (x : Nat -> List Bool)
    (hI : FInv i t W a c w s x) :
    RecG xs k w s \/ Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  have hI0 := hI
  obtain ⟨hx, ht, hW, ha, hc⟩ := hI
  obtain ⟨y1, R1, _, W1, _, k1⟩ := dup_run xs q o a W c h.dp D.aW D.ac D.Wc w x ha hc
  have y1i : y1 i = x i := k1 i D.ia D.d3.iW D.ic
  have y1t : y1 t = x t := k1 t D.ta D.d3.tW D.tc
  have y1W : y1 W = trs w := by rw [W1, hW, Found.Pnp785.app_nil']
  have y1x : binV (y1 i) = s * (w + 2) := by rw [y1i, hx]
  have y1t' : y1 t = [] := by rw [y1t, ht]
  rcases shape_any xs k (s * (w + 2)) w with hF | hB | hE0 | hE1
  · obtain ⟨n, m, hnm, ho, hz⟩ := hF
    cases ea : strAt xs k (s * (w + 2) + w) with
    | none =>
      obtain ⟨N2, y2, R2, i2, t2, _, _⟩ := Found.Pnp945.ones_ok xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 m n
        (s * (w + 2)) y1 y1x y1t' (by rw [y1W, hnm]) ho hz
      obtain ⟨N3, y3, R3⟩ := outchk_end0 xs q (o + 26) k i t Bad h.oc (s * (w + 2) + w) ea y2
        (by rw [i2, Nat.add_assoc, hnm])
      exact Or.inr ⟨7 * w + 2 + N2 + N3, y3, iruns_seq xs q _ _ _ _ _ x y2 y3 (iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2) R3⟩
    | some a' =>
      cases eb : strAt xs k (s * (w + 2) + w + 1) with
      | none =>
        obtain ⟨N2, y2, R2, i2, t2, _, _⟩ := Found.Pnp945.ones_ok xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 m n
          (s * (w + 2)) y1 y1x y1t' (by rw [y1W, hnm]) ho hz
        obtain ⟨N3, y3, R3⟩ := outchk_end1 xs q (o + 26) k i t Bad h.oc D.d3.it (s * (w + 2) + w) a' ea eb y2
          (by rw [i2, Nat.add_assoc, hnm]) t2
        exact Or.inr ⟨7 * w + 2 + N2 + N3, y3, iruns_seq xs q _ _ _ _ _ x y2 y3 (iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2) R3⟩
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
              exact Or.inr (fbody_bad xs q o k i t W a c Bad w s h D x hI0 (Or.inr ⟨⟨n, m, hnm, ho, hz⟩, ea, eb⟩))
  · exact Or.inr (fbody_bad xs q o k i t W a c Bad w s h D x hI0 (Or.inl hB))
  · obtain ⟨d, s', hs, h1, h2⟩ := hE0
    obtain ⟨N2, y2, R2⟩ := fld_end0 xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 s' d (s * (w + 2)) y1 y1x y1t'
      (by rw [y1W, hs]) h1 h2
    exact Or.inr ⟨7 * w + 2 + N2, y2, iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2⟩
  · obtain ⟨d, e, s', hs, h1, h2, h3, h4⟩ := hE1
    obtain ⟨N2, y2, R2⟩ := fld_end1 xs q (o + 7) k i t W (o + 26) Bad h.fl D.d3 e s' d (s * (w + 2)) y1 y1x y1t'
      (by rw [y1W, hs]) h1 h2 h3 h4
    exact Or.inr ⟨7 * w + 2 + N2, y2, iruns_seq xs q _ _ _ _ _ x y1 y2 R1 R2⟩

theorem fmt_any (xs : List (List Bool)) (q : List IIns) (o K Done k i t W a c Bad w T : Nat)
    (h : FmtLoopAt q o K Done k i t W a c Bad) (D : Dst i t W a c) (KD : KDst K i t W a c)
    (x0 : Nat -> List Bool) :
    forall (r s : Nat) (x : Nat -> List Bool), s + r = T -> LInv i t W a c K w x0 s x -> x K = trs r ->
      Exists fun N => Exists fun y =>
        (IRuns xs q N o x Done y /\ LInv i t W a c K w x0 T y /\ forall u, s <= u -> u < T -> RecG xs k w u) \/
          IRuns xs q N o x Bad y
  | 0, s, x, e, hI, hK => by
    have e2 : s = T := e
    refine ⟨1, x, Or.inl ⟨irun1_pop_nil xs q o K Done (o + 1) (o + 1) h.rl.pk x hK, by rw [← e2]; exact hI,
      fun u hu hu' => absurd (Nat.lt_of_le_of_lt hu (by rw [e2]; exact hu')) (Nat.lt_irrefl _)⟩⟩
  | r + 1, s, x, e, hI, hK => by
    have R1 := pop_one xs q o K Done (o + 51) h.rl r x hK
    have hI1 := linv_upd i t W a c K w KD x0 s x hI (trs r)
    cases body_any xs q (o + 1) k i t W a c Bad w s h.bd D _ hI1.1 with
    | inr hB =>
      obtain ⟨N2, y2, R2⟩ := hB
      exact ⟨1 + N2, y2, Or.inr (iruns_seq xs q _ _ _ _ _ x _ y2 R1 R2)⟩
    | inl hG =>
      obtain ⟨N2, y2, R2, hF, hk⟩ := fbody_ok xs q (o + 1) k i t W a c Bad w s h.bd D _ hI1.1 hG
      have e50 : o + 1 + 50 = o + 51 := Nat.add_assoc o 1 50
      rw [e50] at R2
      have R3 := irun1_jmp xs q (o + 51) o h.rl.jb y2
      have hI2 : LInv i t W a c K w x0 (s + 1) y2 :=
        ⟨hF, fun r' ri rt rW rc rK => (hk r' ri rt rW rc).trans (hI1.2 r' ri rt rW rc rK)⟩
      have hK2 : y2 K = trs r := by
        rw [hk K (Found.Pnp831.beq_symm i K KD.iK) (Found.Pnp831.beq_symm t K KD.tK)
          (Found.Pnp831.beq_symm W K KD.WK) (Found.Pnp831.beq_symm c K KD.cK)]
        exact upd_same x K _
      obtain ⟨N4, y4, hr⟩ := fmt_any xs q o K Done k i t W a c Bad w T h D KD x0 r (s + 1) y2
        (by rw [← e]; lib_nat) hI2 hK2
      have R13 := iruns_seq xs q _ _ _ _ _ x _ y2 R1 (iruns_seq xs q _ 1 _ _ _ _ y2 y2 R2 R3)
      cases hr with
      | inr hb => exact ⟨1 + (N2 + 1) + N4, y4, Or.inr (iruns_seq xs q _ _ _ _ _ x y2 y4 R13 hb)⟩
      | inl hd =>
        obtain ⟨R4, hI4, hG4⟩ := hd
        refine ⟨1 + (N2 + 1) + N4, y4, Or.inl ⟨iruns_seq xs q _ _ _ _ _ x y2 y4 R13 R4, hI4, fun u hu hu' => ?_⟩⟩
        cases Nat.lt_or_ge u (s + 1) with
        | inl lt =>
          have us : u = s := Nat.le_antisymm (Nat.le_of_lt_succ lt) hu
          rw [us]; exact hG
        | inr ge => exact hG4 u ge hu'

end Found.Pnp955

#print axioms Found.Pnp955.shape_any
#print axioms Found.Pnp955.body_any
#print axioms Found.Pnp955.fmt_any

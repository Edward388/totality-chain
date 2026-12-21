/-
  lib/acc/AccMagWeakOrc.lean — T46 shared library, P vs NP cell 5' (S5, GoodW, item (f) of work/PNP_MAG.md): a local
  oracle reduction R from Ld to an oracle Q (queries of length l) leaves only two cases for an ordinary lower bound
  LBloc' Ld S 0 0 (no oracle-free formula of size + leaves ≤ S computes Ld), whatever Q is (in P or not):
    must_contain  every ordinary formula f for Q (on length-l queries) has S < |R|·(|f|+1) + lv R + |R|·lv f:
                  the lower bound for Ld contains a lower bound for Q.
    small_fanin   Q itself is replaced by its Shannon formula (size + 1 ≤ 5·2^l, leaves + 2 ≤ 2·2^l): R becomes an
                  ordinary formula for Ld of size + leaves ≤ |R|·5·2^l + lv R + |R|·2·2^l.
    weak_orc_dich so the lower bound forces S < |R|·(7·2^l) + lv R (the fan-in is large: the window "no lower bound for
                  Q needed" is exactly where the lower bound for Ld is false) and the Q lower bound of must_contain.
  plug_r, LenV: plug of AccMagCor51 with the hypothesis on h needed only on queries of length l.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagMMW
import lib.acc.AccMagDnf

namespace LibAccMagWeakOrc
open Found.Pnp815 LibAccMagLocal LibAccMagDnf LibAccMagDnf2 LibAccMagFix LibAccMagCor51 LibAccMagPlugSz LibAccMagMMW

mutual
/-- every oracle query of R has length l. -/
def LenV (l : Nat) : OV → Prop
  | .var _ => True
  | .neg f => LenV l f
  | .andG ls => LenVL l ls
  | .orG ls => LenVL l ls
  | .modG _ ls => LenVL l ls
  | .orcV is => is.length = l
def LenVL (l : Nat) : OVL → Prop
  | .nil => True
  | .cons f ls => LenV l f ∧ LenVL l ls
end

mutual
theorem ev_plug_r (O Q : List Bool → Bool) (h : OF) (l : Nat)
    (hQ : ∀ (is : List Nat) (x : Nat → Bool), is.length = l → evO O (fun j => x (getN is j)) h = Q (is.map x))
    (x : Nat → Bool) : ∀ R : OV, LenV l R → evO O x (plug h R) = evV Q x R
  | .var _, _ => rfl
  | .neg f, hl => by show (!evO O x (plug h f)) = !evV Q x f; rw [ev_plug_r O Q h l hQ x f hl]
  | .andG ls, hl => (evL_plug_r O Q h l hQ x ls hl).1
  | .orG ls, hl => (evL_plug_r O Q h l hQ x ls hl).2.1
  | .modG m ls, hl => by
    show (match cntO O x m (plugL h ls) with | 0 => false | _ + 1 => true) =
      (match cntV Q x m ls with | 0 => false | _ + 1 => true)
    rw [(evL_plug_r O Q h l hQ x ls hl).2.2 m]
  | .orcV is, hl => (ev_ren O x (getN is) h).trans (hQ is x hl)
theorem evL_plug_r (O Q : List Bool → Bool) (h : OF) (l : Nat)
    (hQ : ∀ (is : List Nat) (x : Nat → Bool), is.length = l → evO O (fun j => x (getN is j)) h = Q (is.map x))
    (x : Nat → Bool) : ∀ ls : OVL, LenVL l ls → allO O x (plugL h ls) = allV Q x ls ∧ anyO O x (plugL h ls) = anyV Q x ls ∧
      ∀ m, cntO O x m (plugL h ls) = cntV Q x m ls
  | .nil, _ => ⟨rfl, rfl, fun _ => rfl⟩
  | .cons f ls, hl => by
    have ih := evL_plug_r O Q h l hQ x ls hl.2
    have hf := ev_plug_r O Q h l hQ x f hl.1
    refine ⟨?_, ?_, fun m => ?_⟩
    · show (evO O x (plug h f) && allO O x (plugL h ls)) = (evV Q x f && allV Q x ls); rw [hf, ih.1]
    · show (evO O x (plug h f) || anyO O x (plugL h ls)) = (evV Q x f || anyV Q x ls); rw [hf, ih.2.1]
    · show (match evO O x (plug h f) with | true => wrapM m (cntO O x m (plugL h ls) + 1) | false => cntO O x m (plugL h ls)) =
        (match evV Q x f with | true => wrapM m (cntV Q x m ls + 1) | false => cntV Q x m ls)
      rw [hf, ih.2.2 m]
end

/-- size + leaves of plug (emb f) R. -/
theorem szlv_plug (f : AF) (R : OV) :
    szO (plug (emb f) R) + lvO (plug (emb f) R) ≤ szV R * (szA f + 1) + (lvV R + szV R * LibAccCompose.lvA f) := by
  have h1 := sz_plug (emb f) R
  have h2 := lv_plug (emb f) R
  rw [sz_emb] at h1; rw [lv_emb] at h2
  exact Nat.add_le_add h1 h2

theorem od_plug_emb (f : AF) (R : OV) : odO (plug (emb f) R) ≤ 0 :=
  Nat.le_trans (od_plug (emb f) R) (Nat.le_of_eq (od_emb f))

theorem fi_plug_emb (f : AF) (R : OV) : fiO (plug (emb f) R) ≤ 0 :=
  fi_plug (emb f) 0 (Nat.le_of_eq (fi_emb f)) R

theorem lt_of_not_le' (a b : Nat) (h : b ≤ a → False) : a < b :=
  match Nat.lt_or_ge a b with
  | .inl hl => hl
  | .inr hg => absurd hg h

/-- **The lower bound for Ld contains a lower bound for the oracle Q.** -/
theorem must_contain (Ld : (Nat → Bool) → Bool) (Q : List Bool → Bool) (S l : Nat) (hLB : LBloc' Ld S 0 0)
    (R : OV) (hl : LenV l R) (hR : ∀ x, evV Q x R = Ld x) (f : AF)
    (hf : ∀ (is : List Nat) (x : Nat → Bool), is.length = l → evA (fun j => x (getN is j)) f = Q (is.map x)) :
    S < szV R * (szA f + 1) + (lvV R + szV R * LibAccCompose.lvA f) :=
  lt_of_not_le' S _ (fun hS =>
    match hLB (fun _ => false) (plug (emb f) R) (Nat.le_trans (szlv_plug f R) hS) (od_plug_emb f R) (fi_plug_emb f R) with
    | ⟨x, hx⟩ => hx ((ev_plug_r (fun _ => false) Q (emb f) l
        (fun is y h => (ev_emb (fun _ => false) _ f).trans (hf is y h)) x R hl).trans (hR x)))

/-- the variables i, i+1, ..., i+k-1. -/
def varsA : Nat → Nat → List AF
  | 0, _ => []
  | k + 1, i => .var i :: varsA k (i + 1)

theorem len_varsA : ∀ k i, (varsA k i).length = k
  | 0, _ => rfl
  | k + 1, i => congrArg Nat.succ (len_varsA k (i + 1))

theorem sum_varsA : ∀ k i, sumSz (varsA k i) = 0
  | 0, _ => rfl
  | k + 1, i => by show 0 + sumSz (varsA k (i + 1)) = 0; rw [sum_varsA k (i + 1)]

theorem shift_varsA (y : Nat → Bool) : ∀ k i, (varsA k (i + 1)).map (evA y) = (varsA k i).map (evA (fun j => y (j + 1)))
  | 0, _ => rfl
  | k + 1, i => by
    show (evA y (.var (i + 1)) :: (varsA k (i + 1 + 1)).map (evA y)) =
      (evA (fun j => y (j + 1)) (.var i) :: (varsA k (i + 1)).map (evA (fun j => y (j + 1))))
    rw [shift_varsA y k (i + 1)]; rfl

theorem map_varsA (x : Nat → Bool) : ∀ is : List Nat, (varsA is.length 0).map (evA (fun j => x (getN is j))) = is.map x
  | [] => rfl
  | a :: is => by
    show (evA (fun j => x (getN (a :: is) j)) (.var 0) :: (varsA is.length (0 + 1)).map (evA (fun j => x (getN (a :: is) j))))
      = x a :: is.map x
    rw [shift_varsA]
    exact congrArg (List.cons (x a)) (map_varsA x is)

/-- Shannon formula of Q on l bits. -/
def shQ (Q : List Bool → Bool) (l : Nat) : AF := sh Q (varsA l 0)

theorem ev_shQ (Q : List Bool → Bool) (l : Nat) (is : List Nat) (x : Nat → Bool) (h : is.length = l) :
    evA (fun j => x (getN is j)) (shQ Q l) = Q (is.map x) := by
  show evA _ (sh Q (varsA l 0)) = _
  rw [ev_sh, ← h, map_varsA]

theorem sz_shQ (Q : List Bool → Bool) (l : Nat) : szA (shQ Q l) + 1 ≤ 5 * 2 ^ l := by
  have h := sz_sh (varsA l 0) Q
  rw [len_varsA, sum_varsA] at h
  exact Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _) (Nat.le_trans h (Nat.le_of_eq (Nat.mul_comm _ _)))

theorem lv_sh_vars : ∀ (k i : Nat) (O : List Bool → Bool), LibAccCompose.lvA (sh O (varsA k i)) + 2 ≤ 2 * 2 ^ k
  | 0, _, O => by
    show LibAccCompose.lvA (cond (O []) ttF ffF) + 2 ≤ 2 * 2 ^ 0
    cases O [] with
    | true => exact Nat.le_refl 2
    | false => exact Nat.le_refl 2
  | k + 1, i, O => by
    have h1 := lv_sh_vars k (i + 1) (fun v => O (true :: v))
    have h2 := lv_sh_vars k (i + 1) (fun v => O (false :: v))
    show 1 + (LibAccCompose.lvA (sh (fun v => O (true :: v)) (varsA k (i + 1))) + 0) +
      ((1 + (LibAccCompose.lvA (sh (fun v => O (false :: v)) (varsA k (i + 1))) + 0)) + 0) + 2 ≤ 2 * 2 ^ (k + 1)
    generalize LibAccCompose.lvA (sh (fun v => O (true :: v)) (varsA k (i + 1))) = a at h1
    generalize LibAccCompose.lvA (sh (fun v => O (false :: v)) (varsA k (i + 1))) = b at h2
    have e : 1 + (a + 0) + ((1 + (b + 0)) + 0) + 2 = (a + 2) + (b + 2) := by lib_nat
    rw [e]
    refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
    show 2 * 2 ^ k + 2 * 2 ^ k = 2 * (2 ^ k * 2)
    generalize 2 ^ k = P; lib_nat

theorem lv_shQ (Q : List Bool → Bool) (l : Nat) : LibAccCompose.lvA (shQ Q l) ≤ 2 * 2 ^ l :=
  Nat.le_trans (Nat.le_add_right _ 2) (lv_sh_vars l 0 Q)

/-- **Small fan-in: the oracle is simulated directly**, so R gives an ordinary formula for Ld. -/
theorem small_fanin (Ld : (Nat → Bool) → Bool) (Q : List Bool → Bool) (l : Nat) (R : OV) (hl : LenV l R)
    (hR : ∀ x, evV Q x R = Ld x) (O : List Bool → Bool) :
    (∀ x, evO O x (plug (emb (shQ Q l)) R) = Ld x) ∧ odO (plug (emb (shQ Q l)) R) ≤ 0 ∧
    fiO (plug (emb (shQ Q l)) R) ≤ 0 ∧
    szO (plug (emb (shQ Q l)) R) + lvO (plug (emb (shQ Q l)) R) ≤ szV R * (5 * 2 ^ l) + (lvV R + szV R * (2 * 2 ^ l)) :=
  ⟨fun x => (ev_plug_r O Q (emb (shQ Q l)) l (fun is y h => (ev_emb O _ _).trans (ev_shQ Q l is y h)) x R hl).trans (hR x),
   od_plug_emb _ R, fi_plug_emb _ R,
   Nat.le_trans (szlv_plug (shQ Q l) R)
     (Nat.add_le_add (Nat.mul_le_mul_left _ (sz_shQ Q l)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (lv_shQ Q l)) _))⟩

/-- **Dichotomy for a weak oracle**: a lower bound for Ld forces large fan-in and contains a lower bound for Q. -/
theorem weak_orc_dich (Ld : (Nat → Bool) → Bool) (Q : List Bool → Bool) (S l : Nat) (hLB : LBloc' Ld S 0 0)
    (R : OV) (hl : LenV l R) (hR : ∀ x, evV Q x R = Ld x) :
    S < szV R * (5 * 2 ^ l) + (lvV R + szV R * (2 * 2 ^ l)) ∧
    ∀ f : AF, (∀ (is : List Nat) (x : Nat → Bool), is.length = l → evA (fun j => x (getN is j)) f = Q (is.map x)) →
      S < szV R * (szA f + 1) + (lvV R + szV R * LibAccCompose.lvA f) :=
  ⟨lt_of_not_le' S _ (fun hS =>
    match small_fanin Ld Q l R hl hR (fun _ => false) with
    | ⟨hev, hod, hfi, hsz⟩ =>
      match hLB (fun _ => false) _ (Nat.le_trans hsz hS) hod hfi with
      | ⟨x, hx⟩ => hx (hev x)),
   fun f hf => must_contain Ld Q S l hLB R hl hR f hf⟩

end LibAccMagWeakOrc

#print axioms LibAccMagWeakOrc.ev_plug_r
#print axioms LibAccMagWeakOrc.evL_plug_r
#print axioms LibAccMagWeakOrc.szlv_plug
#print axioms LibAccMagWeakOrc.od_plug_emb
#print axioms LibAccMagWeakOrc.fi_plug_emb
#print axioms LibAccMagWeakOrc.lt_of_not_le'
#print axioms LibAccMagWeakOrc.must_contain
#print axioms LibAccMagWeakOrc.len_varsA
#print axioms LibAccMagWeakOrc.sum_varsA
#print axioms LibAccMagWeakOrc.shift_varsA
#print axioms LibAccMagWeakOrc.map_varsA
#print axioms LibAccMagWeakOrc.ev_shQ
#print axioms LibAccMagWeakOrc.sz_shQ
#print axioms LibAccMagWeakOrc.lv_sh_vars
#print axioms LibAccMagWeakOrc.lv_shQ
#print axioms LibAccMagWeakOrc.small_fanin
#print axioms LibAccMagWeakOrc.weak_orc_dich

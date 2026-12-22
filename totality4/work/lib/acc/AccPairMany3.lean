/-
  lib/acc/AccPairMany3.lean — T46 shared library, P vs NP cell 5' (round 519). Depth-3 MOD_m circuits (C3M) on blocks
  of B bits. For a block pair b < c, a middle gate reaching both blocks reads the first block through a code below
  m * m^x (x its bottom gates touching both blocks with nonzero weight): the block-b-only part mod m and the block-b
  share mod m of each crossing bottom gate (code3, code3_lt, mid_cong). By pair_absW (pair_absV up to equality of
  codes), 2^B <= m * prod_g (m * m^(x_g)) over middle gates reaching both blocks (pair_many3).
    pair_absW, botY, botZ, bot_split, code3_lt, a0P, crossS, alJ, code3, mid_cong, reachB, midA3, midB3, pair_many3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairAbsV
import lib.acc.AccPairManyMod
namespace LibAccPairMany3
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_add)
open LibAccRowSig (cond_split)
open LibAccPairTouch (ipB anyT anyT_false)
open LibAccBitInj (bitN bit_inj)
open LibAccPairAbsC (ip_unit_r)
open LibAccPairAbsV (pq clsV clsV_lt clsV_inj)
open LibAccPairModM (embM blkM fkM fk_embM)
open LibAccPairModM3 (midM C3M nzM gsum_md term_zero nz_false)
open LibAccPairManyMod (tB sw_split y_part z_part ign_c ign_b)

/-- **pair_absV with the read given only up to equality of codes.** -/
theorem pair_absW (m L : Nat) (q : Nat → Nat) (hpos : 0 < m) (E : (Nat → Bool) → (Nat → Bool) → Nat → Bool) (r : Nat)
    (G : Nat → (Nat → Bool) → Nat) (h : Nat → Nat → Nat) (T : Nat → Bool) (isA isB : Nat → Bool)
    (al : Nat → (Nat → Bool) → Nat) (hal : ∀ g y, al g y < q g)
    (hA : ∀ g, g < r → isA g = true → ∀ w z z' : Nat → Bool, md m (G g (E w z)) = md m (G g (E w z')))
    (hB : ∀ g, g < r → isB g = true → ∀ w w' z : Nat → Bool, md m (G g (E w z)) = md m (G g (E w' z)))
    (hC : ∀ g, g < r → isA g = false → isB g = false → ∀ w w' z : Nat → Bool, al g w = al g w' →
      md m (G g (E w z)) = md m (G g (E w' z)))
    (hc : ∀ y z : Nat → Bool, T (md m (gsum (fun g => h g (md m (G g (E y z)))) r)) = ipB y z L)
    (hL : m * pq q (fun g => isA g || isB g) r < Nat.pow 2 L) : False := by
  let Z0 : Nat → Bool := fun _ => false
  let As : (Nat → Bool) → Nat := fun w => gsum (fun g => cond (isA g) (h g (md m (G g (E w Z0)))) 0) r
  let Rs : (Nat → Bool) → (Nat → Bool) → Nat := fun w z =>
    gsum (fun g => cond (isA g) 0 (h g (md m (G g (E w z))))) r
  have key : ∀ w z : Nat → Bool, gsum (fun g => h g (md m (G g (E w z)))) r = As w + Rs w z := by
    intro w z
    show _ = gsum _ r + gsum _ r
    rw [← gsum_add]
    apply gsum_congr
    intro g hg
    rw [← cond_split]
    cases ha : isA g
    · rfl
    · show h g (md m (G g (E w z))) = h g (md m (G g (E w Z0)))
      rw [hA g hg ha w z Z0]
  let Y : Nat → Nat → Bool := fun i s => bitN s i
  let M := m * pq q (fun g => isA g || isB g) r
  let c : Nat → Nat := fun i => clsV q (fun g => isA g || isB g) al (md m (As (Y i))) (Y i) r
  obtain ⟨i, i', hii, hiM, heq⟩ := LibAccPhpEq.php_eq M c (fun i _ => clsV_lt m q (fun g => isA g || isB g) al _ (Y i) (md_lt hpos _) (fun g => hal g (Y i)) r)
  have ci := clsV_inj q (fun g => isA g || isB g) al _ _ (Y i) (Y i') (fun g => hal g (Y i)) (fun g => hal g (Y i')) r heq
  have rows : ∀ z : Nat → Bool, ipB (Y i) z L = ipB (Y i') z L := by
    intro z
    have rr : Rs (Y i) z = Rs (Y i') z := by
      apply gsum_congr
      intro g hg
      cases ha : isA g
      · show h g (md m (G g (E (Y i) z))) = h g (md m (G g (E (Y i') z)))
        cases hb : isB g
        · have hs : (isA g || isB g) = false := by rw [ha, hb]; rfl
          rw [hC g hg ha hb (Y i) (Y i') z (ci.2 g hg hs)]
        · rw [hB g hg hb (Y i) (Y i') z]
      · rfl
    rw [← hc (Y i) z, ← hc (Y i') z, key (Y i) z, key (Y i') z, rr, md_add hpos, ci.1, ← md_add hpos]
  have hi'L : i' < Nat.pow 2 L := Nat.lt_of_le_of_lt hiM hL
  have hiL : i < Nat.pow 2 L := Nat.lt_trans hii hi'L
  have same : i = i' := bit_inj L i i' hiL hi'L (fun s hs => by
    have w := rows (fun t => Nat.beq t s)
    rw [ip_unit_r, ip_unit_r, LibAccSignQ.blt_lt hs] at w
    exact w)
  exact Nat.lt_irrefl i (same ▸ hii)

/-- bottom gate j with the block-b part of its weights. -/
def botY (B b : Nat) (a : Nat → Nat) : Nat → Nat := fun t => cond (blkM B b t) (a t) 0
def botZ (B b : Nat) (a : Nat → Nat) : Nat → Nat := fun t => cond (blkM B b t) 0 (a t)

theorem bot_split (m : Nat) (hpos : 0 < m) (B n b c : Nat) (hbc : b ≠ c) (a : Nat → Nat) (w z : Nat → Bool) :
    md m (sw a (embM B b c w z) n) = md m (md m (sw (botY B b a) (embM B b c w (fun _ => false)) n)
      + md m (sw (botZ B b a) (embM B b c (fun _ => false) z) n)) := by
  rw [sw_split (fun j => blkM B b j) a _ n, md_add hpos,
    y_part m hpos B n b c hbc a w z, z_part m hpos B n b c a w z]
  rfl

section
variable (m B n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat)

def a0P (w : Nat → Bool) : Nat :=
  md m (gsum (fun j => cond (tB m B n (a j) c) 0 (cw g j * hb j (md m (sw (a j) (embM B b c w (fun _ => false)) n)))) r)

def crossS (j : Nat) : Bool := !(tB m B n (a j) b && tB m B n (a j) c && nzM m (cw g j))

def alJ (j : Nat) (w : Nat → Bool) : Nat := md m (sw (botY B b (a j)) (embM B b c w (fun _ => false)) n)

def code3 (w : Nat → Bool) : Nat :=
  clsV (fun _ => m) (crossS m B n b c a cw g) (alJ m B n b c a) (a0P m B n r b c a hb cw g w) w r

def reachB : Bool := anyT (fun j => tB m B n (a j) c && nzM m (cw g j)) r
end

theorem code3_lt (m : Nat) (hpos : 0 < m) (B n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat) (w : Nat → Bool) :
    code3 m B n r b c a hb cw g w < m * pq (fun _ => m) (crossS m B n b c a cw g) r :=
  clsV_lt m (fun _ => m) _ _ _ w (md_lt hpos _) (fun _ => md_lt hpos _) r

theorem mid_cong (m : Nat) (hpos : 0 < m) (B n r b c : Nat) (hbc : b ≠ c) (a hb cw : Nat → Nat → Nat) (g : Nat)
    (w w' z : Nat → Bool) (h0 : a0P m B n r b c a hb cw g w = a0P m B n r b c a hb cw g w')
    (hj : ∀ j, j < r → crossS m B n b c a cw g j = false → alJ m B n b c a j w = alJ m B n b c a j w') :
    md m (midM m n r a hb cw g (embM B b c w z)) = md m (midM m n r a hb cw g (embM B b c w' z)) := by
  have split : ∀ x : Nat → Bool, midM m n r a hb cw g x
      = gsum (fun j => cond (tB m B n (a j) c) 0 (cw g j * hb j (md m (sw (a j) x n)))) r
        + gsum (fun j => cond (tB m B n (a j) c) (cw g j * hb j (md m (sw (a j) x n))) 0) r := by
    intro x
    show gsum _ r = _
    rw [← gsum_add]
    apply gsum_congr
    intro j _
    show _ = cond (tB m B n (a j) c) 0 _ + cond (tB m B n (a j) c) _ 0
    cases tB m B n (a j) c
    · exact (Nat.add_zero _).symm
    · exact (Nat.zero_add _).symm
  have s1 : ∀ v : Nat → Bool, md m (gsum (fun j => cond (tB m B n (a j) c) 0
      (cw g j * hb j (md m (sw (a j) (embM B b c v z) n)))) r) = a0P m B n r b c a hb cw g v := by
    intro v
    show _ = md m (gsum _ r)
    apply congrArg (md m)
    apply gsum_congr
    intro j _
    cases e : tB m B n (a j) c
    · show cw g j * hb j (md m (sw (a j) (embM B b c v z) n)) = cw g j * hb j (md m (sw (a j) (embM B b c v (fun _ => false)) n))
      rw [ign_c m hpos B n b c (a j) e v z (fun _ => false)]
    · rfl
  have s2 : md m (gsum (fun j => cond (tB m B n (a j) c) (cw g j * hb j (md m (sw (a j) (embM B b c w z) n))) 0) r)
      = md m (gsum (fun j => cond (tB m B n (a j) c) (cw g j * hb j (md m (sw (a j) (embM B b c w' z) n))) 0) r) := by
    apply gsum_md m hpos _ _ r
    intro j hjr
    cases ec : tB m B n (a j) c
    · rfl
    · show md m (cw g j * hb j (md m (sw (a j) (embM B b c w z) n))) = md m (cw g j * hb j (md m (sw (a j) (embM B b c w' z) n)))
      cases eb : tB m B n (a j) b
      · rw [ign_b m hpos B n b c (a j) eb w w' z]
      · cases en : nzM m (cw g j)
        · exact term_zero m hpos _ _ _ (nz_false m en)
        · have cs : crossS m B n b c a cw g j = false := by
            show (!(tB m B n (a j) b && tB m B n (a j) c && nzM m (cw g j))) = false
            rw [eb, ec, en]; rfl
          have ej := hj j hjr cs
          rw [bot_split m hpos B n b c hbc (a j) w z, bot_split m hpos B n b c hbc (a j) w' z]
          have e1 : md m (sw (botY B b (a j)) (embM B b c w (fun _ => false)) n) = alJ m B n b c a j w := rfl
          have e2 : md m (sw (botY B b (a j)) (embM B b c w' (fun _ => false)) n) = alJ m B n b c a j w' := rfl
          rw [e1, e2, ej]
  rw [split, split, md_add hpos, md_add hpos _ (gsum _ r), s1 w, s1 w', h0, s2]

theorem midA3 (m : Nat) (hpos : 0 < m) (B n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat)
    (hr : reachB m B n r c a cw g = false) (w z z' : Nat → Bool) :
    md m (midM m n r a hb cw g (embM B b c w z)) = md m (midM m n r a hb cw g (embM B b c w z')) :=
  gsum_md m hpos _ _ r (fun j hj => by
    have p := anyT_false _ r hr j hj
    cases ht : tB m B n (a j) c
    · show md m (cw g j * hb j (md m (sw (a j) (embM B b c w z) n))) = md m (cw g j * hb j (md m (sw (a j) (embM B b c w z') n)))
      rw [ign_c m hpos B n b c (a j) ht w z z']
    · rw [ht, Bool.true_and] at p
      exact term_zero m hpos _ _ _ (nz_false m p))

theorem midB3 (m : Nat) (hpos : 0 < m) (B n r b c : Nat) (a hb cw : Nat → Nat → Nat) (g : Nat)
    (hr : reachB m B n r b a cw g = false) (w w' z : Nat → Bool) :
    md m (midM m n r a hb cw g (embM B b c w z)) = md m (midM m n r a hb cw g (embM B b c w' z)) :=
  gsum_md m hpos _ _ r (fun j hj => by
    have p := anyT_false _ r hr j hj
    cases ht : tB m B n (a j) b
    · show md m (cw g j * hb j (md m (sw (a j) (embM B b c w z) n))) = md m (cw g j * hb j (md m (sw (a j) (embM B b c w' z) n)))
      rw [ign_b m hpos B n b c (a j) ht w w' z]
    · rw [ht, Bool.true_and] at p
      exact term_zero m hpos _ _ _ (nz_false m p))

/-- **Depth-3 MOD_m on B-bit blocks: 2^B <= m * prod over middle gates reaching both blocks of m * m^(x_g).** -/
theorem pair_many3 (m B : Nat) (hpos : 0 < m) (n r q k : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3M m n r q a hb cw hm T x = fkM B x k) (b c : Nat) (hbc : b < c) (hck : c < k) :
    Nat.pow 2 B ≤ m * pq (fun g => m * pq (fun _ => m) (crossS m B n b c a cw g) r)
      (fun g => !reachB m B n r c a cw g || !reachB m B n r b a cw g) q := by
  match Nat.lt_or_ge (m * pq (fun g => m * pq (fun _ => m) (crossS m B n b c a cw g) r)
      (fun g => !reachB m B n r c a cw g || !reachB m B n r b a cw g) q) (Nat.pow 2 B) with
  | .inr g => exact g
  | .inl hL =>
    exfalso
    exact pair_absW m B (fun g => m * pq (fun _ => m) (crossS m B n b c a cw g) r) hpos (embM B b c) q
      (fun g x => midM m n r a hb cw g x) hm T
      (fun g => !reachB m B n r c a cw g) (fun g => !reachB m B n r b a cw g)
      (fun g w => code3 m B n r b c a hb cw g w)
      (fun g w => code3_lt m hpos B n r b c a hb cw g w)
      (fun g _ ha w z z' => by
        cases e : reachB m B n r c a cw g
        · exact midA3 m hpos B n r b c a hb cw g e w z z'
        · rw [e] at ha; exact Bool.noConfusion ha)
      (fun g _ hb' w w' z => by
        cases e : reachB m B n r b a cw g
        · exact midB3 m hpos B n r b c a hb cw g e w w' z
        · rw [e] at hb'; exact Bool.noConfusion hb')
      (fun g _ _ _ w w' z he => by
        have ci := clsV_inj (fun _ => m) (crossS m B n b c a cw g) (alJ m B n b c a) _ _ w w'
          (fun _ => md_lt hpos _) (fun _ => md_lt hpos _) r he
        exact mid_cong m hpos B n r b c (Nat.ne_of_lt hbc) a hb cw g w w' z ci.1 ci.2)
      (fun y z => (hC _).trans (fk_embM B k b c hbc hck y z))
      hL

end LibAccPairMany3

#print axioms LibAccPairMany3.pair_absW
#print axioms LibAccPairMany3.bot_split
#print axioms LibAccPairMany3.code3_lt
#print axioms LibAccPairMany3.mid_cong
#print axioms LibAccPairMany3.midA3
#print axioms LibAccPairMany3.midB3
#print axioms LibAccPairMany3.pair_many3

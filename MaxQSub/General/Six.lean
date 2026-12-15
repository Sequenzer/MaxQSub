import MaxQSub.General.Sharp
import MaxQSub.General.Transposition

namespace MaxQSub.General

section Recurrence

theorem growth_of_recursion {a : ℕ → ℝ} {t r : ℝ} (hr : 0 < r) (hrt : 1 ≤ r * (t - r))
    (ha : ∀ i, a (i + 2) = t * a (i + 1) - a i) (h0 : 0 < a 0) (h1 : r * a 0 ≤ a 1) (i : ℕ) :
    0 < a i ∧ r * a i ≤ a (i + 1) := by
  induction i with
  | zero => exact ⟨h0, h1⟩
  | succ i ih =>
    obtain ⟨hpos, hle⟩ := ih
    have htr : 0 < t - r := pos_of_mul_pos_right (zero_lt_one.trans_le hrt) hr.le
    refine ⟨(mul_pos hr hpos).trans_le hle, ?_⟩
    rw [ha]
    nlinarith [mul_le_mul_of_nonneg_left hle htr.le, mul_le_mul_of_nonneg_right hrt hpos.le]

theorem christoffelDarboux {e d : ℕ → ℝ} {y x : ℝ}
    (he : ∀ i, e (i + 2) = (x - 2) * e (i + 1) - e i)
    (hd : ∀ i, d (i + 2) = (y - 2) * d (i + 1) - d i)
    (h0 : e 0 * d 1 - e 1 * d 0 = (y - x) * (e 0 * d 0)) (j : ℕ) :
    e j * d (j + 1) - e (j + 1) * d j = (y - x) * ∑ i ∈ Finset.range (j + 1), e i * d i := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [he, hd, Finset.sum_range_succ, mul_add, ← ih]
    ring

theorem drop_of_le {e d : ℕ → ℝ} {t t' : ℝ} (htt : t' ≤ t) {n : ℕ}
    (he : ∀ i, e (i + 2) = t' * e (i + 1) - e i) (hd : ∀ i, d (i + 2) = t * d (i + 1) - d i)
    (hepos : ∀ i, 0 < e i) (hdpos : ∀ i, 0 < d i)
    (h : t * (e (n + 1) * d n) ≤ t' * (e n * d (n + 1))) {j : ℕ} (hj : n ≤ j) :
    t * (e (j + 1) * d j) ≤ t' * (e j * d (j + 1)) := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    have h1 := mul_pos (hepos j) (hdpos (j + 1))
    have h2 := mul_pos (hepos (j + 1)) (hdpos j)
    have key : t' * (e (j + 1) * d j) ≤ t * (e j * d (j + 1)) := by
      have := mul_le_mul_of_nonneg_right htt h2.le
      have := mul_le_mul_of_nonneg_right htt h1.le
      linarith
    rw [he, hd]
    linarith

end Recurrence

theorem max_mul_add_lt {a b h s t : ℝ} (ha : a * h + s < t) (hb : b * h + s < t) :
    max a b * h + s < t := by
  rcases max_choice a b with hab | hab <;> rwa [hab]

theorem isSpread_six : IsSpread (dimension (6 : ℝ)) (endedDimension 6) (933 / 250) (116 / 125) := by
  have hd := growth_of_recursion (a := dimension (6 : ℝ)) (t := 4) (r := 933 / 250) (by norm_num)
    (by norm_num) (fun i => by rw [dimension_succ_succ]; norm_num) (by norm_num [dimension])
    (by norm_num [dimension])
  have hl := growth_of_recursion (a := endedDimension (6 : ℝ)) (t := 4) (r := 933 / 250)
    (by norm_num) (by norm_num) (fun i => by rw [endedDimension_succ_succ]; norm_num)
    (by norm_num [endedDimension]) (by norm_num [endedDimension])
  have hle : ∀ i, endedDimension (6 : ℝ) i ≤ dimension 6 i := fun i => by
    cases i with
    | zero => norm_num [dimension, endedDimension]
    | succ i => linarith [dimension_eq_add (6 : ℝ) i, (hl i).1]
  refine ⟨by norm_num, by norm_num, fun i => (hd i).1, fun i => (hl i).1, fun i => (hd i).2,
    fun i => (hl i).2, hle, fun i => ?_, fun a b => ?_, fun a b => ?_⟩
  · cases i with
    | zero => norm_num [dimension, endedDimension]
    | succ i =>
      rw [dimension_eq_add]
      linarith [(hl i).2]
  · rcases a with _ | a
    · simp only [dimension, zero_add, one_mul]
      linarith [hle b, (hl b).1]
    rcases b with _ | b
    · simp only [endedDimension, add_zero, mul_one]
      linarith [(hd (a + 1)).1]
    have := mul_le_of_growth (by norm_num) (hd a).1 (hl b).1 (hd a).2 (hl b).2
      (dimension_add 6 a b)
    linarith [mul_pos (hd (a + 1)).1 (hl (b + 1)).1]
  · rcases a with _ | a
    · simp only [endedDimension, zero_add, one_mul]
      linarith [(hl b).1]
    rcases b with _ | b
    · simp only [endedDimension, add_zero, mul_one]
      linarith [(hl (a + 1)).1]
    have := mul_le_of_growth (by norm_num) (hl a).1 (hl b).1 (hl a).2 (hl b).2
      (endedDimension_add 6 a b)
    linarith [mul_pos (hl (a + 1)).1 (hl (b + 1)).1]

variable {x : ℝ}

theorem upperBound_six_even (x : ℝ) (i : ℕ) :
    upperBound 6 x (2 * (i + 1)) = dimension 6 i * ((6 - x) * (16 - x) / 20) := by
  rw [upperBound, ite_eq_left (by simp), show 2 * (i + 1) / 2 - 1 = i by omega]
  norm_num

theorem upperBound_six_odd (x : ℝ) (i : ℕ) :
    upperBound 6 x (2 * i + 1) = x * (6 - x) / 6 * endedDimension 6 i := by
  rw [upperBound, ite_eq_right (by simp), show (2 * i + 1) / 2 = i by omega]
  ring

theorem lowerBound_six_even (x : ℝ) (i : ℕ) : lowerBound 6 x (upperBound 6 x) (2 * (i + 1)) =
    x * (6 - x) / 6 * endedDimension 6 i / doubledFactor 6 (i + 1) := by
  rw [lowerBound, ite_eq_left (by simp), show 2 * (i + 1) - 1 = 2 * i + 1 by omega,
    show 2 * (i + 1) / 2 = i + 1 by omega, upperBound_six_odd]

theorem lowerBound_six_odd (x : ℝ) (i : ℕ) : lowerBound 6 x (upperBound 6 x) (2 * (i + 1) + 1) =
    x ^ 2 * (dimension 6 i * ((6 - x) * (16 - x) / 20)) / sharedFactor 6 (i + 1) := by
  rw [lowerBound, ite_eq_right (by simp), show 2 * (i + 1) + 1 - 1 = 2 * (i + 1) by omega,
    show (2 * (i + 1) + 1) / 2 = i + 1 by omega, upperBound_six_even]

theorem doubledFactor_six_ge (i : ℕ) : 577 / 1000 ≤ doubledFactor (6 : ℝ) (i + 1) := by
  have h := isSpread_six.l_pos i
  have : 2 * dimension (6 : ℝ) i / (6 * endedDimension 6 i) ≤ 423 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [isSpread_six.d_le_l i]
  rw [doubledFactor, Nat.add_sub_cancel]
  linarith

theorem sharedFactor_six_bounds (i : ℕ) :
    433 / 125 ≤ sharedFactor (6 : ℝ) (i + 1) ∧ sharedFactor (6 : ℝ) (i + 1) ≤ 6 := by
  have h := isSpread_six.l_pos i
  have h' := isSpread_six.d_pos (i + 1)
  have : 2 * 6 * endedDimension (6 : ℝ) i / dimension 6 (i + 1) ≤ 317 / 125 := by
    rw [div_le_div_iff₀ h' (by norm_num), dimension_eq_add]
    linarith [isSpread_six.l_growth i]
  rw [sharedFactor, Nat.add_sub_cancel]
  have h0 : 0 < 2 * 6 * endedDimension (6 : ℝ) i / dimension 6 (i + 1) := by positivity
  exact ⟨by linarith, by linarith⟩

theorem odd_gap_six (x : ℝ) (j : ℕ) : (dimensionRatio 6 x j - dimensionRatio 6 x (j + 1)) ^ 2 /
    (1 / dimension 6 j - 1 / dimension 6 (j + 1)) =
      ((6 - x) * ∑ i ∈ Finset.range (j + 1), dimension x i * dimension 6 i) ^ 2 /
        (dimension 6 j * dimension 6 (j + 1) * (dimension 6 (j + 1) - dimension 6 j)) := by
  rw [dimensionRatio, dimensionRatio, gap_eq (isSpread_six.d_pos j)
    (dimension_lt_succ (by norm_num) j), christoffelDarboux (dimension_succ_succ x)
      (dimension_succ_succ 6) (by simp only [dimension]; ring)]

theorem even_gap_six (x : ℝ) (j : ℕ) : (endedRatio 6 x j - endedRatio 6 x (j + 1)) ^ 2 /
    (1 / endedDimension 6 j - 1 / endedDimension 6 (j + 1)) =
      ((6 - x) * ∑ i ∈ Finset.range (j + 1), endedDimension x i * endedDimension 6 i) ^ 2 /
        (endedDimension 6 j * endedDimension 6 (j + 1) *
          (endedDimension 6 (j + 1) - endedDimension 6 j)) := by
  rw [endedRatio, endedRatio, gap_eq (isSpread_six.l_pos j)
    (endedDimension_lt_succ (by norm_num) j), christoffelDarboux (endedDimension_succ_succ x)
      (endedDimension_succ_succ 6) (by simp only [endedDimension]; ring)]

def bern : List ℕ → ℝ → ℝ
  | [], _ => 0
  | a :: c, x => a * (6 - x) ^ c.length + (5 * x - 23) * bern c x

theorem bern_pos {x : ℝ} (hx : 23 / 5 ≤ x) (hx' : x < 6) {a : ℕ} (ha : 0 < a) (c : List ℕ) :
    0 < bern (a :: c) x := by
  have hu : 0 ≤ 5 * x - 23 := by linarith
  have hδ : 0 < 6 - x := by linarith
  have hnonneg : ∀ c : List ℕ, 0 ≤ bern c x := fun c => by
    induction c with
    | nil => exact le_rfl
    | cons b c ih => exact add_nonneg (by positivity) (mul_nonneg hu ih)
  exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hu (hnonneg c))

theorem pos_of_bern {x t K : ℝ} {p a : ℕ} {c : List ℕ} (hx : 23 / 5 ≤ x) (hx' : x < 6) (hK : 0 < K)
    (ha : 0 < a) (h : (6 - x) ^ 2 / (K * x ^ p) * bern (a :: c) x = t) : 0 < t := by
  have hδ : 0 < 6 - x := by linarith
  have hx0 : 0 < x := by linarith
  exact h ▸ mul_pos (by positivity) (bern_pos hx hx' ha c)

macro "bernstein_identity" : tactic => `(tactic| (
  norm_num [exactBound, heightRatio, lowerBound, endedRatio, dimensionRatio, dimension,
    endedDimension, doubledFactor, sharedFactor, sharedLength, evenMass, Nat.even_iff, bern]
  field_simp
  ring))

theorem not_oddComparison_six_exact_three (hx : 23 / 5 ≤ x) (hx' : x < 6) :
    ¬ OddComparison 6 x (exactBound 6 x) 3 := by
  have hx0 : 0 < x := by linarith
  rw [OddComparison, not_le]
  refine max_mul_add_lt ?_ ?_
  · rw [← sub_pos]
    refine pos_of_bern hx hx' (by norm_num) (by norm_num) (p := 3)
      (K := 826199156746764371340)
      (a := 1105388085078603063045)
      (c :=
        [5577183642520463406642, 10391566895157517511328, 10572556020842234496288,
         6797788556961799214812, 2956815667695436324680, 897344063438869937520,
         191247261594966160416, 28170793096794501696, 2739308859896194944, 158583722882561280,
         4146984974771712]) ?_
    bernstein_identity
  · rw [← sub_pos]
    refine pos_of_bern hx hx' (by norm_num) (by norm_num) (p := 3)
      (K := 39680233943240827440)
      (a := 150984084881123406657)
      (c :=
        [514595991244947039081, 780986759570169898212, 700489448800710881928,
         414062627415365384032, 169790415990007953504, 49373728459174965888, 10195008100244388864,
         1466375622454169856, 140026255313819904, 7994275682964480, 206815001352192]) ?_
    bernstein_identity

theorem not_oddComparison_six_exact_four (hx : 23 / 5 ≤ x) (hx' : x < 6) :
    ¬ OddComparison 6 x (exactBound 6 x) 4 := by
  have hx0 : 0 < x := by linarith
  rw [OddComparison, not_le]
  refine max_mul_add_lt ?_ ?_
  · rw [← sub_pos]
    refine pos_of_bern hx hx' (by norm_num) (by norm_num) (p := 4)
      (K := 893962305637516588440411080)
      (a := 2258139142004828857491316171)
      (c :=
        [11146100337074034929870944788, 22048044705338072452548537204,
         24692557947089786738898826408, 17926459520969590090469446262,
         9013690515292129176119785032, 3244766590133005564888241652, 846807442340417393338290096,
         159529888095197362099299538, 21204471703363419518867280, 1890514256023570906489968,
         101623584122178060396096, 2492815303782383869728]) ?_
    bernstein_identity
  · rw [← sub_pos]
    refine pos_of_bern hx hx' (by norm_num) (by norm_num) (p := 5)
      (K := 152586161602359038137394580)
      (a := 2341274316740323925250248508)
      (c :=
        [9713939213581376887676843478, 18200043484500893174153210322,
         20514407301165683699123189640, 15581548611679900599385409447,
         8443785373467861573555117482, 3364875958637320227093004890, 999702721897171822630014444,
         221645836257179711521100277, 36245298563638928879235354, 4251582962420410243905192,
         338903790454196781807888, 16459837056159463247760, 367961101229383451424]) ?_
    bernstein_identity

theorem not_oddComparison_six_exact_five (hx : 23 / 5 ≤ x) (hx' : x < 6) :
    ¬ OddComparison 6 x (exactBound 6 x) 5 := by
  have hx0 : 0 < x := by linarith
  rw [OddComparison, not_le]
  refine max_mul_add_lt ?_ ?_
  · rw [← sub_pos]
    refine pos_of_bern hx hx' (by norm_num) (by norm_num) (p := 5)
      (K := 188602417120786258998206914116224551944)
      (a := 2184684307900943301281637681585493015521)
      (c :=
        [13709261078391350044660083142275004708404, 37518508931721056741428145265778070503340,
         61389270616346343751908230421592542348864, 68329401792001688255524060047902724868872,
         55393152509067542813022699555816921759328, 34053008600372723336944744772845541098232,
         16272395457537898832611335623726628289440, 6133904821365548361660587207517905599382,
         1837453111544791584900111000116520437388, 437938475023197888413749711660635385536,
         82648940801241315848211579062533925376, 12207462737704633165341342992337392832,
         1382253955197406640758769909818566528, 115915618139877643646251938754603008,
         6785984408770985196437776635475968, 247678329412577009342938765487616,
         4244375859922770058799288884224]) ?_
    bernstein_identity
  · rw [← sub_pos]
    refine pos_of_bern hx hx' (by norm_num) (by norm_num) (p := 5)
      (K := 972106741871878742746703537349618720)
      (a := 17431456819144132333698714114106815810)
      (c :=
        [94324513984071811357038314860099923633, 236015364721755442081444842777838089648,
         364352763661186137613197735328970609160, 389856715208938405137513843712579822272,
         307465742718533641553862830552239462384, 185345907300612634053625702941705715424,
         87323323702878794294686417677281467776, 32578252491476391256653200960192030040,
         9685125099280438520368651707856540464, 2295399802378920223900817195591793408,
         431385401067036786530879459967184896, 63518101437106576368361573087138560,
         7175382262814920638762674522058240, 600672625491921784501442258903040,
         35118551629900069217367932067840, 1280504557571060400445565614080,
         21927163845684805625860485120]) ?_
    bernstein_identity

theorem not_evenComparison_six_exact_four (hx : 23 / 5 ≤ x) (hx' : x < 6) :
    ¬ EvenComparison 6 x (exactBound 6 x) 4 := by
  have hx0 : 0 < x := by linarith
  rw [EvenComparison, not_le]
  refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left (operatorBound_sq_le
    (by norm_num [sharedFactor, sharedLength, evenMass, dimension, endedDimension, Nat.even_iff])
    (by norm_num [dimension])) (mul_nonneg (by norm_num [Nat.even_iff, sharedFactor,
      doubledFactor, dimension, endedDimension, div_nonneg, sq_nonneg]) (sq_nonneg _))) _) ?_
  rw [← sub_pos]
  refine pos_of_bern hx hx' (by norm_num) (by norm_num) (p := 4)
    (K := 210848530314598480227900715200)
    (a := 421207164477624388678594867725)
    (c :=
      [2868690912656366473545696304500, 6339223339462248149527710436800,
       7464285503749154199804912620880, 5548699178891658053174789983544,
       2816725347062997892503275308656, 1015032621168039301532433303120,
       263716878886061282105097807360, 49273864685410464890428340160, 6478505637055594321277138688,
       570271333954341522435846912, 30224916350862697278720000, 730323030394736022297600]) ?_
  bernstein_identity

theorem not_evenComparison_six_exact_five (hx : 23 / 5 ≤ x) (hx' : x < 6) :
    ¬ EvenComparison 6 x (exactBound 6 x) 5 := by
  have hx0 : 0 < x := by linarith
  rw [EvenComparison, not_le]
  refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left (operatorBound_sq_le
    (by norm_num [sharedFactor, sharedLength, evenMass, dimension, endedDimension, Nat.even_iff])
    (by norm_num [dimension])) (mul_nonneg (by norm_num [Nat.even_iff, sharedFactor,
      doubledFactor, dimension, endedDimension, div_nonneg, sq_nonneg]) (sq_nonneg _))) _) ?_
  rw [← sub_pos]
  refine pos_of_bern hx hx' (by norm_num) (by norm_num) (p := 5)
    (K := 25963302533079926152083850981803894865698000)
    (a := 237603384206470035664297874608575845406108951)
    (c :=
      [1413100784827311740673493530649623227161403517,
       3499140712374117482630184059645990502584083782,
       5048663968152657710045835463449356319905149596,
       4860095391842009899244443289148938488695476704,
       3347827077159826957072592376805663356648416112,
       1717178393321401140148903345333351921874106024,
       670902601830249713382381040991580861819257904,
       201915942513770860557507262202131884853821582, 46908644153247742746212326207894857387134868,
       8355762693706845802854162930356074634348760, 1121925272166747719945072134303960794186000,
       110002892983588038000135711970671070500000, 7439810149421496101574456236972081496000,
       310498081552347990381100115947286582400, 6030188588665886073206394603430828800]) ?_
  bernstein_identity


theorem upperBound_six (x : ℝ) (s : ℕ) : upperBound 6 x s = if Even s then
    dimension 6 (s / 2 - 1) * ((6 - x) * (16 - x) / 20) else x * (6 - x) / 6 * endedDimension 6 (s / 2) := by
  rw [upperBound]
  split_ifs <;> ring

theorem not_oddComparison_six_mid (hx : 23 / 5 ≤ x) (hx' : x < 6) {m : ℕ} (hm : 6 ≤ m) (hm' : m ≤ 10) :
    ¬ OddComparison 6 x (upperBound 6 x) m := by
  rw [OddComparison, not_le, odd_gap_six]
  simp only [lowerBound, upperBound_six]
  have hδ : 0 < 6 - x := by linarith
  generalize 6 - x = δ at hδ ⊢
  obtain ⟨v, rfl⟩ : ∃ v, x = 23 / 5 + v := ⟨x - 23 / 5, by ring⟩
  have hv : 0 ≤ v := by linarith
  interval_cases m <;>
  · refine max_mul_add_lt ?_ ?_ <;>
    · norm_num [Finset.sum_range_succ, dimension, endedDimension, sharedFactor, doubledFactor,
        Nat.even_iff]
      rw [← sub_pos]
      ring_nf
      positivity

theorem not_evenComparison_six_mid (hx : 23 / 5 ≤ x) (hx' : x < 6) {m : ℕ} (hm : 6 ≤ m)
    (hm' : m ≤ 12) : ¬ EvenComparison 6 x (upperBound 6 x) m := by
  have hφ : 1 - dimensionRatio 6 x 1 ^ 2 = (6 - x) * (x + 4) / 25 := by
    simp only [dimensionRatio, dimension]
    ring
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [EvenComparison, not_le, Nat.add_sub_cancel, even_left_eq (by norm_num), even_gap_six, hφ]
  have hδ : 0 < 6 - x := by linarith
  have hj : 5 ≤ j := by omega
  have hj' : j ≤ 11 := by omega
  interval_cases j <;>
  · refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left (operatorBound_sq_le
      (by norm_num [sharedFactor, sharedLength, evenMass, dimension, endedDimension, Nat.even_iff])
      (by norm_num [dimension])) (mul_nonneg (by norm_num [Nat.even_iff, sharedFactor,
        doubledFactor, dimension, endedDimension, div_nonneg, sq_nonneg]) (sq_nonneg _))) _) ?_
    simp only [lowerBound, upperBound_six]
    generalize 6 - x = δ at hδ ⊢
    obtain ⟨v, rfl⟩ : ∃ v, x = 23 / 5 + v := ⟨x - 23 / 5, by ring⟩
    have hv : 0 ≤ v := by linarith
    norm_num [Finset.sum_range_succ, dimension, endedDimension, sharedFactor, doubledFactor,
      evenMass, sharedLength, Nat.even_iff]
    rw [← sub_pos]
    ring_nf
    positivity

theorem dimension_growth_left (hx : 23 / 5 ≤ x) (i : ℕ) :
    0 < dimension x i ∧ 21 / 10 * dimension x i ≤ dimension x (i + 1) :=
  growth_of_recursion (by norm_num) (by linarith) (dimension_succ_succ x)
    (by norm_num [dimension]) (by simp only [dimension]; linarith) i

theorem endedDimension_growth_left (hx : 23 / 5 ≤ x) (i : ℕ) :
    0 < endedDimension x i ∧ 21 / 10 * endedDimension x i ≤ endedDimension x (i + 1) :=
  growth_of_recursion (by norm_num) (by linarith) (endedDimension_succ_succ x)
    (by norm_num [endedDimension]) (by simp only [endedDimension]; linarith) i

theorem odd_gap_six_ge (hx : 23 / 5 ≤ x) (hx' : x < 6) {j : ℕ} (hj : 10 ≤ j) :
    ((6 - x) / 4) ^ 2 * 19 ≤ (dimensionRatio 6 x (j + 1) - dimensionRatio 6 x (j + 1 + 1)) ^ 2 /
      (1 / dimension 6 (j + 1) - 1 / dimension 6 (j + 1 + 1)) := by
  have hd := isSpread_six.d_pos
  have he := fun i => (dimension_growth_left hx i).1
  have hdrop := drop_of_le (t := 4) (t' := x - 2) (n := 1) (by linarith)
    (dimension_succ_succ x) (fun i => by rw [dimension_succ_succ]; norm_num) he hd
    (by simp only [dimension]; nlinarith) (show 1 ≤ j + 1 by omega)
  refine le_trans ?_ (gap_ge_of_fall (θ := (6 - x) / 4) (by linarith) (he _) (hd _)
    (dimension_lt_succ (by norm_num) _) (by linarith))
  gcongr
  rw [le_div_iff₀ (hd _)]
  refine square_growth (r := 21 / 10) (t := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) he (fun i => (dimension_growth_left hx i).2)
    (fun i => by linarith [dimension_succ_le (y := 6) (by norm_num) i]) ?_ hj
  obtain ⟨v, rfl⟩ : ∃ v, x = 23 / 5 + v := ⟨x - 23 / 5, by ring⟩
  have hv : 0 ≤ v := by linarith
  norm_num [dimension]
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem even_gap_six_ge (hx : 23 / 5 ≤ x) (hx' : x < 6) {j : ℕ} (hj : 11 ≤ j) :
    ((6 - x) / 4) ^ 2 * 16 ≤ (endedRatio 6 x (j + 1) - endedRatio 6 x (j + 1 + 1)) ^ 2 /
      (1 / endedDimension 6 (j + 1) - 1 / endedDimension 6 (j + 1 + 1)) := by
  have hd := isSpread_six.l_pos
  have he := fun i => (endedDimension_growth_left hx i).1
  have hdrop := drop_of_le (t := 4) (t' := x - 2) (n := 0) (by linarith)
    (endedDimension_succ_succ x) (fun i => by rw [endedDimension_succ_succ]; norm_num) he hd
    (by simp only [endedDimension]; linarith) (Nat.zero_le (j + 1))
  refine le_trans ?_ (gap_ge_of_fall (θ := (6 - x) / 4) (by linarith) (he _) (hd _)
    (endedDimension_lt_succ (by norm_num) _) (by linarith))
  gcongr
  rw [le_div_iff₀ (hd _)]
  refine square_growth (r := 21 / 10) (t := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) he (fun i => (endedDimension_growth_left hx i).2)
    (fun i => by linarith [endedDimension_succ_le (y := 6) (by norm_num) (i + 1)]) ?_ hj
  obtain ⟨v, rfl⟩ : ∃ v, x = 23 / 5 + v := ⟨x - 23 / 5, by ring⟩
  have hv : 0 ≤ v := by linarith
  norm_num [endedDimension]
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem lowerBound_six_even_le (hx : 23 / 5 ≤ x) (hx' : x < 6) (i : ℕ) :
    lowerBound 6 x (upperBound 6 x) (2 * (i + 1)) ≤ x * (6 - x) / 6 / (577 / 1000) * endedDimension 6 i := by
  have h := isSpread_six.l_pos i
  have hδ : 0 < 6 - x := by linarith
  have hx0 : 0 < x := by linarith
  rw [lowerBound_six_even]
  calc _ ≤ x * (6 - x) / 6 * endedDimension 6 i / (577 / 1000) := by
        gcongr
        exact doubledFactor_six_ge i
    _ = _ := by ring

theorem lowerBound_six_odd_le (hx' : x < 6) (i : ℕ) :
    lowerBound 6 x (upperBound 6 x) (2 * (i + 1) + 1) ≤
      x ^ 2 * ((6 - x) * (16 - x) / 20) / (433 / 125) * dimension 6 i := by
  have h := isSpread_six.d_pos i
  have hδ : 0 < 6 - x := by linarith
  have hδ' : 0 < 16 - x := by linarith
  rw [lowerBound_six_odd]
  calc _ ≤ x ^ 2 * (dimension 6 i * ((6 - x) * (16 - x) / 20)) / (433 / 125) := by
        gcongr
        exact (sharedFactor_six_bounds i).1
    _ = _ := by ring

theorem odd_even_constant_six (hx' : x < 6) :
    x * (6 - x) / 6 / (577 / 1000) * ((6 - x) * (16 - x) / 20) / (116 / 125) *
      (1 + 1 / (933 / 250)) < ((6 - x) / 4) ^ 2 * 19 := by
  have hδ : 0 < (6 - x) ^ 2 := by have : 0 < 6 - x := by linarith
                                  positivity
  have h : x * (16 - x) ≤ 60 := by nlinarith
  calc _ = (6 - x) ^ 2 * (x * (16 - x) * (1000 / 577 / 120 * (125 / 116) * (1183 / 933))) := by ring
    _ < (6 - x) ^ 2 * (19 / 16) := by gcongr; linarith
    _ = _ := by ring

theorem odd_odd_constant_six (hx : 23 / 5 ≤ x) (hx' : x < 6) :
    x ^ 2 * ((6 - x) * (16 - x) / 20) / (433 / 125) * (x * (6 - x) / 6) / (116 / 125) *
      (1 + 1 / (933 / 250)) < ((6 - x) / 4) ^ 2 * 19 * (x ^ 2 / 6) := by
  have hδ : 0 < ((6 - x) * x) ^ 2 := by have : 0 < 6 - x := by linarith
                                        positivity
  have h : x * (16 - x) ≤ 60 := by nlinarith
  calc _ = ((6 - x) * x) ^ 2 *
        (x * (16 - x) * (125 / 433 / 120 * (125 / 116) * (1183 / 933))) := by ring
    _ < ((6 - x) * x) ^ 2 * (19 / 96) := by gcongr; linarith
    _ = _ := by ring

theorem even_even_constant_six (hx : 23 / 5 ≤ x) (hx' : x < 6) :
    x ^ 2 * ((6 - x) * (16 - x) / 20) ^ 2 *
        ((1 + 1 / (933 / 250)) ^ 2 / (6 * (116 / 125 * (933 / 250))) +
          2 * (1 + 1 / (933 / 250)) / (433 / 125 * (116 / 125 * (933 / 250) ^ 2))) +
      x * (6 - x) / 6 * ((6 - x) * (x + 4) / 25) * 4 / (116 / 125) <
        ((6 - x) / 4) ^ 2 * 16 * (x ^ 2 / 6) := by
  have hδ : 0 < (6 - x) ^ 2 := by have : 0 < 6 - x := by linarith
                                  positivity
  have h1 : (16 - x) ^ 2 ≤ 130 := by nlinarith
  have h2 : x ^ 2 * (16 - x) ^ 2 ≤ x ^ 2 * 130 := by gcongr
  have h3 : x * (x + 4) ≤ 187 / 100 * x ^ 2 := by nlinarith
  calc _ = (6 - x) ^ 2 * (x ^ 2 * (16 - x) ^ 2 / 400 *
        ((1183 / 933) ^ 2 / (6 * (116 / 125 * (933 / 250))) +
          2 * (1183 / 933) / (433 / 125 * (116 / 125 * (933 / 250) ^ 2))) +
            x * (x + 4) * (4 * 125 / 116 / 150)) := by ring
    _ < (6 - x) ^ 2 * (x ^ 2 / 6) := by
        gcongr
        have : 0 < x ^ 2 := by positivity
        linarith
    _ = _ := by ring

theorem even_odd_constant_six (hx : 23 / 5 ≤ x) (hx' : x < 6) :
    (x * (6 - x) / 6) ^ 2 / (577 / 1000) * ((1 + 2 / (933 / 250)) / (116 / 125)) +
      (6 - x) * (16 - x) / 20 * (x * (6 - x) / 6 + x ^ 2 * ((6 - x) * (16 - x) / 20) / (433 / 125) *
        ((1 + 1 / (933 / 250)) / (933 / 250))) / (116 / 125) <
        ((6 - x) / 4) ^ 2 * 16 * (x ^ 2 / 6) := by
  have hδ : 0 < (6 - x) ^ 2 := by have : 0 < 6 - x := by linarith
                                  positivity
  have h1 : (16 - x) ^ 2 ≤ 130 := by nlinarith
  have h2 : x ^ 2 * (16 - x) ^ 2 ≤ x ^ 2 * 130 := by gcongr
  have h3 : x * (16 - x) ≤ 62 / 25 * x ^ 2 := by nlinarith
  calc _ = (6 - x) ^ 2 * (x ^ 2 * (1000 / 577 / 36 * (1433 / 933) * (125 / 116)) +
        x * (16 - x) * (125 / 116 / 120) + x ^ 2 * (16 - x) ^ 2 *
          (125 / 433 / 400 * (125 / 116) * (1183 / 933) * (250 / 933))) := by ring
    _ < (6 - x) ^ 2 * (x ^ 2 / 6) := by
        gcongr
        have : 0 < x ^ 2 := by positivity
        linarith
    _ = _ := by ring

theorem not_oddComparison_six_even (hx : 23 / 5 ≤ x) (hx' : x < 6) {i : ℕ} (hi : 4 ≤ i) :
    ¬ OddComparison 6 x (upperBound 6 x) (2 * (i + 2)) := by
  have hδ : 0 < 6 - x := by linarith
  have hδ' : 0 < 16 - x := by linarith
  rw [OddComparison, ite_eq_left (by simp), mul_one, not_le]
  refine (lt_of_le_of_lt ?_ (odd_even_constant_six hx')).trans_le
    (odd_gap_six_ge hx hx' (show 10 ≤ 2 * i + 3 by omega))
  rw [show upperBound 6 x (2 * (i + 2) + 2) = _ from upperBound_six_even x (i + 2),
    show upperBound 6 x (2 * (i + 2)) = _ from upperBound_six_even x (i + 1)]
  refine isSpread_six.odd_even_bound (by positivity) ?_ i (lowerBound_six_even_le hx hx' (i + 1))
    (lowerBound_six_even_le hx hx' (i + 2))
  calc (6 - x) * (16 - x) / 20 ≤ (6 - x) * (x * (1000 / 577 / 6)) := by
        rw [mul_div_assoc]
        gcongr
        linarith
    _ = _ := by ring

theorem not_oddComparison_six_odd (hx : 23 / 5 ≤ x) (hx' : x < 6) {i : ℕ} (hi : 3 ≤ i) :
    ¬ OddComparison 6 x (upperBound 6 x) (2 * (i + 2) + 1) := by
  have hδ : 0 < 6 - x := by linarith
  have hδ' : 0 < 16 - x := by linarith
  have hx0 : 0 < x := by linarith
  rw [OddComparison, ite_eq_right (by simp), not_le]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (odd_odd_constant_six hx hx'))
    (mul_le_mul_of_nonneg_right (odd_gap_six_ge hx hx' (show 10 ≤ 2 * i + 4 by omega))
      (by positivity))
  rw [show 2 * (i + 2) + 1 + 2 = 2 * (i + 3) + 1 by ring, upperBound_six_odd, upperBound_six_odd]
  refine isSpread_six.odd_odd_bound (by positivity) ?_ i (lowerBound_six_odd_le hx' (i + 1))
    (lowerBound_six_odd_le hx' (i + 2))
  have h : 1 / 6 ≤ x * (16 - x) / 20 / (433 / 125) := by nlinarith
  calc x * (6 - x) / 6 = x * (6 - x) * (1 / 6) := by ring
    _ ≤ x * (6 - x) * (x * (16 - x) / 20 / (433 / 125)) := by gcongr
    _ = _ := by ring

theorem not_evenComparison_six_even (hx : 23 / 5 ≤ x) (hx' : x < 6) {i : ℕ} (hi : 4 ≤ i) :
    ¬ EvenComparison 6 x (upperBound 6 x) (2 * (i + 3)) := by
  have hδ : 0 < 6 - x := by linarith
  have hδ' : 0 < 16 - x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨hC, hC'⟩ := evenMass_bounds (N := 6) (by norm_num) (2 * i + 5)
  have hE := isSpread_six.l_pos (2 * i + 5)
  have hshared := (sharedFactor_six_bounds (i + 1)).1
  have hlen : sharedLength (2 * (i + 3)) = i + 2 := by
    rw [sharedLength, ite_eq_left (by simp)]
    omega
  have hop := operatorBound_sq_le (N := 6) (m := 2 * (i + 3))
    (by rw [hlen]; exact (mul_pos ((by norm_num : (0 : ℝ) < 433 / 125).trans_le hshared) hC).le)
    (isSpread_six.d_pos _)
  rw [hlen] at hop
  have hφ : 1 - dimensionRatio 6 x 1 ^ 2 = (6 - x) * (x + 4) / 25 := by
    simp only [dimensionRatio, dimension]
    ring
  rw [EvenComparison, ite_eq_left (by simp), ite_eq_left (by simp), not_le,
    show 2 * (i + 3) = 2 * i + 5 + 1 by ring, Nat.add_sub_cancel, even_left_eq (by norm_num)]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (even_even_constant_six hx hx'))
    (mul_le_mul_of_nonneg_right (even_gap_six_ge hx hx' (show 11 ≤ 2 * i + 4 by omega))
      (by positivity))
  rw [show upperBound 6 x (2 * i + 5 + 1) = _ from upperBound_six_even x (i + 2),
    show upperBound 6 x (2 * i + 5) = _ from upperBound_six_odd x (i + 2), hφ,
    show (2 * i + 5 + 1) / 2 - 1 = i + 2 by omega, show (2 * i + 5 + 1) / 2 + 1 = i + 4 by omega]
  refine isSpread_six.even_even_bound (by norm_num) (by positivity) (by positivity) (by norm_num)
    hshared i ?_ hop (by linarith [dimension_succ_le (y := 6) (by norm_num) (i + 2)])
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hE] at hC'
  linarith [show 6 * evenMass 6 (2 * (i + 3)) * endedDimension 6 (2 * i + 5) ≤ (1 : ℝ) from hC']

theorem not_evenComparison_six_odd (hx : 23 / 5 ≤ x) (hx' : x < 6) {i : ℕ} (hi : 4 ≤ i) :
    ¬ EvenComparison 6 x (upperBound 6 x) (2 * (i + 2) + 1) := by
  have hδ : 0 < 6 - x := by linarith
  have hδ' : 0 < 16 - x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨hC, hC'⟩ := evenMass_bounds (N := 6) (by norm_num) (2 * i + 4)
  have hshared := sharedFactor_six_bounds (i + 2)
  have hlen : sharedLength (2 * (i + 2) + 1) = i + 3 := by
    rw [sharedLength, ite_eq_right (by simp)]
    omega
  have hop := operatorBound_sq_le (N := 6) (m := 2 * (i + 2) + 1)
    (by rw [hlen]; exact (mul_pos ((by norm_num : (0 : ℝ) < 433 / 125).trans_le hshared.1) hC).le)
    (isSpread_six.d_pos _)
  rw [hlen] at hop
  rw [EvenComparison, ite_eq_right (by simp), ite_eq_right (by simp), not_le,
    show 2 * (i + 2) + 1 = 2 * i + 4 + 1 by ring, Nat.add_sub_cancel, even_left_eq (by norm_num)]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (even_odd_constant_six hx hx'))
    (mul_le_mul_of_nonneg_right (even_gap_six_ge hx hx' (show 11 ≤ 2 * i + 3 by omega))
      (by positivity))
  rw [show upperBound 6 x (2 * i + 4 + 1 + 2) = _ from upperBound_six_odd x (i + 3),
    show upperBound 6 x (2 * i + 4 + 1) = _ from upperBound_six_odd x (i + 2),
    show upperBound 6 x (2 * i + 4) = _ from upperBound_six_even x (i + 1),
    show (2 * i + 4) / 2 = i + 2 by omega]
  exact isSpread_six.even_odd_bound (by positivity) (by positivity) (by positivity)
    (by norm_num) (doubledFactor_six_ge (i + 1)) i
    (hop.trans (add_le_add_left ((mul_le_mul_of_nonneg_right hshared.2 hC.le).trans hC') _))
    (lowerBound_six_odd_le hx' (i + 2))

theorem not_comparison_six_exact (hx : 23 / 5 ≤ x) (hx' : x < 6) {k : ℕ} (hk : 7 ≤ k)
    (hk' : k ≤ 11) : ¬ Comparison 6 x (exactBound 6 x) k := by
  obtain rfl | rfl | rfl | rfl | rfl : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  · rw [Comparison, ite_eq_right (by decide)]
    exact not_oddComparison_six_exact_three hx hx'
  · rw [Comparison, ite_eq_left (by decide)]
    exact not_evenComparison_six_exact_four hx hx'
  · rw [Comparison, ite_eq_right (by decide)]
    exact not_oddComparison_six_exact_four hx hx'
  · rw [Comparison, ite_eq_left (by decide)]
    exact not_evenComparison_six_exact_five hx hx'
  · rw [Comparison, ite_eq_right (by decide)]
    exact not_oddComparison_six_exact_five hx hx'

theorem not_comparison_six (hx : 23 / 5 ≤ x) (hx' : x < 6) {k : ℕ} (hk : 12 ≤ k) :
    ¬ Comparison 6 x (upperBound 6 x) k := by
  rw [Comparison]
  split_ifs with hkeven
  · obtain ⟨m, rfl⟩ := hkeven.two_dvd
    rw [Nat.mul_div_cancel_left _ two_pos]
    rcases Nat.lt_or_ge m 13 with hm | hm
    · exact not_evenComparison_six_mid hx hx' (by omega) (by omega)
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
      exact not_evenComparison_six_even hx hx' (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      exact not_evenComparison_six_odd hx hx' (by omega)
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 hkeven
    rw [show (2 * m + 1) / 2 = m by omega]
    rcases Nat.lt_or_ge m 11 with hm | hm
    · exact not_oddComparison_six_mid hx hx' (by omega) (by omega)
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      exact not_oddComparison_six_even hx hx' (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      exact not_oddComparison_six_odd hx hx' (by omega)

end MaxQSub.General

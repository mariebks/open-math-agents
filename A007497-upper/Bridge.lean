import Mathlib

/-! A kernel-checked interval certificate for the finite analytic part of the A007497 proof. -/
namespace IteratedSigma.Bridge
open Real

private abbrev D : ℕ := 2048
private abbrev A : ℕ := 2048000000
private abbrev lo (k : ℕ) : ℕ := 693147 * k
private abbrev hi (k : ℕ) : ℕ := 693148 * k

private theorem log_lower {m d k : ℕ} (hd : 0 < d)
    (h : 2^k * d^D ≤ m^D) :
    (lo k : ℝ) / A ≤ log ((m : ℝ) / d) := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have p : (2:ℝ)^k ≤ ((m:ℝ)/d)^D := by
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast h
  have hlog := log_le_log (by positivity : 0 < (2:ℝ)^k) p
  rw [log_pow,log_pow] at hlog
  have h2 : (0.693147:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  have bound := (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)).trans hlog
  push_cast [lo] at *
  norm_num [A,D] at *
  linarith only [bound]

private theorem log_upper {m d k : ℕ} (hm : 0 < m) (hd : 0 < d)
    (h : m^D ≤ 2^k * d^D) :
    log ((m : ℝ) / d) ≤ (hi k : ℝ) / A := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have p : ((m:ℝ)/d)^D ≤ (2:ℝ)^k := by
    rw [div_pow]
    apply (div_le_iff₀ (by positivity)).2
    exact_mod_cast h
  have hlog := log_le_log (by positivity : 0 < ((m:ℝ)/d)^D) p
  rw [log_pow,log_pow] at hlog
  have h2 : log 2 ≤ (0.693148:ℝ) := by linarith only [log_two_lt_d9]
  have bound := hlog.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k))
  push_cast [hi] at *
  norm_num [A,D] at *
  linarith only [bound]

private structure Block where
  first : ℕ
  last : ℕ
  lowerIndex : ℕ
  upperIndex : ℕ
  innerIndex : ℕ
  outerIndex : ℕ

private def Block.envelopeNumerator (b : Block) : ℕ :=
  2058*A + (b.last-1000)*hi b.innerIndex

private def Block.check (b : Block) : Bool := decide (
  1000 ≤ b.first ∧ b.first ≤ b.last ∧ 0 < b.upperIndex ∧
  2^b.lowerIndex * 1^D ≤ b.first^D ∧
  b.last^D ≤ 2^b.upperIndex * 1^D ∧
  (2*hi b.upperIndex)^D ≤ 2^b.innerIndex * A^D ∧
  b.envelopeNumerator^D ≤ 2^b.outerIndex * A^D ∧
  1782*(hi b.outerIndex)^2 + 649*A^2 < 2000*(hi b.outerIndex)*(lo b.lowerIndex))

private theorem increasing {v w : ℝ} (hv : 1 ≤ v) (hvw : v ≤ w) :
    891/500*v+649/1000/v ≤ 891/500*w+649/1000/w := by
  have hw := hv.trans hvw
  have vp : 0 < v := by linarith
  have wp : 0 < w := by linarith
  have hp : (1:ℝ) ≤ v*w := one_le_mul_of_one_le_of_one_le hv hw
  have hc : 0 ≤ 891/500 - (649/1000)/(v*w) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (mul_pos vp wp)).mpr
    linarith
  have he : (891/500*w+649/1000/w) - (891/500*v+649/1000/v) =
      (w-v)*(891/500-(649/1000)/(v*w)) := by field_simp; ring
  exact sub_nonneg.mp (he ▸ mul_nonneg (sub_nonneg.mpr hvw) hc)

private def Estimate (n : ℕ) : Prop :=
  let v := log (2058 + ((n : ℝ) - 1000) * log (2 * log n))
  891/500*v + 649/1000/v < 2*log n

set_option maxRecDepth 6000 in
private theorem block_sound {b : Block} (check : b.check = true)
    {n : ℕ} (hl : b.first ≤ n) (hu : n ≤ b.last) : Estimate n := by
  obtain ⟨h1000,horder,hpos,a1,a2,a3,a4,margin⟩ := of_decide_eq_true check
  have hlow := log_lower (d:=1) (by decide) a1
  have hhigh := log_upper (m:=b.last) (by omega) (d:=1) (by decide) a2
  simp only [Nat.cast_one,div_one] at hlow hhigh
  have hln : (lo b.lowerIndex:ℝ)/A ≤ log n :=
    hlow.trans (log_le_log (by exact_mod_cast (by omega : 0 < b.first)) (by exact_mod_cast hl))
  have hun : log n ≤ (hi b.upperIndex:ℝ)/A :=
    (log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hu)).trans hhigh
  have hthree : log (3:ℝ) ≤ log n := log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n))
  have hnlog : 1 ≤ log n := by linarith only [hthree,log_three_gt_d9]
  have hbi := log_upper (m:=2 * hi b.upperIndex) (by unfold hi; omega) (d:=A) (by decide) a3
  rw [Nat.cast_mul, Nat.cast_ofNat] at hbi
  have hinter : log (2*log n) ≤ (hi b.innerIndex:ℝ)/A := by
    apply le_trans _ hbi
    apply log_le_log (by linarith)
    linarith only [hun]
  have hinterpos : 0 ≤ log (2*log n) := log_nonneg (by linarith)
  let e : ℝ := 2058 + ((n:ℝ)-1000)*log (2*log n)
  have hx : (1000:ℝ) ≤ n := by exact_mod_cast (by omega : 1000 ≤ n)
  have he : 2058 ≤ e := le_add_of_nonneg_right (mul_nonneg (by linarith) hinterpos)
  have vpos : 1 ≤ log e := by
    have h := log_le_log (by norm_num : (0:ℝ)<3) (by linarith : 3 ≤ e)
    linarith only [h,log_three_gt_d9]
  have hem : 0 < b.envelopeNumerator := by unfold Block.envelopeNumerator; exact Nat.add_pos_left (by decide) _
  have hout := log_upper hem (d:=A) (by decide) a4
  have hg : e ≤ (b.envelopeNumerator:ℝ) / A := by
    have last1000 : 1000 ≤ b.last := by omega
    unfold Block.envelopeNumerator
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub last1000]
    have hl' : (n:ℝ) ≤ b.last := by exact_mod_cast hu
    have hmult := mul_le_mul (by linarith : (n:ℝ)-1000 ≤ b.last-1000) hinter hinterpos (by linarith)
    dsimp [e]
    norm_num [A] at hmult ⊢
    linarith only [hmult]
  have hv : log e ≤ (hi b.outerIndex:ℝ)/A :=
    (log_le_log (by linarith) hg).trans hout
  have hR := increasing vpos hv
  let w := (hi b.outerIndex:ℝ)/A
  have wp : 0 < w := by dsimp [w]; linarith
  have hreal : (1782:ℝ)*(hi b.outerIndex:ℝ)^2 + 649*(A:ℝ)^2 <
      2000*(hi b.outerIndex:ℝ)*(lo b.lowerIndex:ℝ) := by exact_mod_cast margin
  have hh : 891/500*w+649/1000/w < 2*((lo b.lowerIndex:ℝ)/A) := by
    apply (mul_lt_mul_iff_left₀ wp).mp
    field_simp [ne_of_gt wp]
    dsimp [w,A]
    norm_num [A] at hreal ⊢
    nlinarith only [hreal]
  exact hR.trans_lt (hh.trans_le (by linarith only [hln]))


private def covers : List Block → ℕ → ℕ → Bool
  | [], first, last => decide (last < first)
  | b :: bs, first, last =>
    decide (b.first = first) && b.check && covers bs (b.last+1) last

private theorem covers_sound (bs : List Block) {first last : ℕ}
    (h : covers bs first last = true) {n : ℕ} (hn : first ≤ n) (ht : n ≤ last) : Estimate n := by
  induction bs generalizing first with
  | nil =>
    simp only [covers,decide_eq_true_eq] at h
    omega
  | cons b bs ih =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hfirst,hcheck⟩,hrest⟩ := h
    by_cases stop : n ≤ b.last
    · exact block_sound hcheck (hfirst ▸ hn) stop
    · exact ih hrest (by omega)

private def blocks : List Block := [
  ⟨1000, 1061, 20409, 20585, 7784, 22765⟩,
  ⟨1062, 1120, 20587, 20745, 7807, 22966⟩,
  ⟨1121, 1176, 20747, 20889, 7827, 23146⟩,
  ⟨1177, 1229, 20891, 21020, 7846, 23308⟩,
  ⟨1230, 1280, 21021, 21140, 7863, 23456⟩,
  ⟨1281, 1329, 21141, 21251, 7878, 23592⟩,
  ⟨1330, 1376, 21252, 21353, 7892, 23717⟩,
  ⟨1377, 1421, 21355, 21449, 7905, 23833⟩,
  ⟨1422, 1464, 21450, 21537, 7918, 23939⟩,
  ⟨1465, 1506, 21538, 21620, 7929, 24040⟩,
  ⟨1507, 1546, 21621, 21698, 7940, 24133⟩,
  ⟨1547, 1585, 21699, 21771, 7950, 24221⟩,
  ⟨1586, 1622, 21772, 21839, 7959, 24303⟩,
  ⟨1623, 1658, 21840, 21904, 7968, 24380⟩,
  ⟨1659, 1693, 21905, 21966, 7976, 24453⟩,
  ⟨1694, 1727, 21967, 22025, 7984, 24523⟩,
  ⟨1728, 1761, 22026, 22082, 7991, 24591⟩,
  ⟨1762, 1793, 22083, 22136, 7999, 24654⟩,
  ⟨1794, 1824, 22136, 22186, 8005, 24714⟩,
  ⟨1825, 1855, 22187, 22236, 8012, 24772⟩,
  ⟨1856, 1885, 22237, 22283, 8018, 24828⟩,
  ⟨1886, 1915, 22284, 22330, 8024, 24882⟩,
  ⟨1916, 1944, 22331, 22375, 8030, 24934⟩,
  ⟨1945, 1972, 22375, 22417, 8036, 24984⟩,
  ⟨1973, 2000, 22417, 22458, 8041, 25032⟩,
  ⟨2001, 2027, 22459, 22498, 8047, 25079⟩,
  ⟨2028, 2054, 22499, 22537, 8052, 25124⟩,
  ⟨2055, 2080, 22538, 22574, 8057, 25168⟩,
  ⟨2081, 2106, 22575, 22611, 8061, 25210⟩,
  ⟨2107, 2131, 22611, 22646, 8066, 25251⟩,
  ⟨2132, 2156, 22646, 22680, 8070, 25290⟩,
  ⟨2157, 2181, 22681, 22714, 8075, 25330⟩,
  ⟨2182, 2205, 22715, 22747, 8079, 25367⟩,
  ⟨2206, 2229, 22747, 22779, 8083, 25404⟩,
  ⟨2230, 2252, 22779, 22809, 8087, 25439⟩,
  ⟨2253, 2275, 22809, 22839, 8091, 25474⟩,
  ⟨2276, 2298, 22839, 22869, 8095, 25508⟩,
  ⟨2299, 2321, 22869, 22898, 8099, 25542⟩,
  ⟨2322, 2343, 22898, 22926, 8102, 25574⟩,
  ⟨2344, 2365, 22926, 22954, 8106, 25606⟩,
  ⟨2366, 2388, 22954, 22982, 8109, 25638⟩,
  ⟨2389, 2410, 22983, 23009, 8113, 25670⟩,
  ⟨2411, 2432, 23010, 23036, 8116, 25700⟩,
  ⟨2433, 2453, 23036, 23062, 8120, 25730⟩,
  ⟨2454, 2474, 23062, 23087, 8123, 25758⟩,
  ⟨2475, 2496, 23087, 23113, 8126, 25788⟩,
  ⟨2497, 2517, 23113, 23138, 8129, 25816⟩,
  ⟨2518, 2538, 23138, 23162, 8133, 25845⟩,
  ⟨2539, 2559, 23162, 23187, 8136, 25872⟩,
  ⟨2560, 2580, 23187, 23211, 8139, 25900⟩,
  ⟨2581, 2601, 23211, 23235, 8142, 25927⟩,
  ⟨2602, 2622, 23235, 23259, 8145, 25954⟩,
  ⟨2623, 2643, 23259, 23282, 8148, 25981⟩,
  ⟨2644, 2663, 23282, 23304, 8151, 26006⟩,
  ⟨2664, 2683, 23304, 23326, 8153, 26031⟩,
  ⟨2684, 2704, 23327, 23350, 8156, 26058⟩,
  ⟨2705, 2725, 23350, 23372, 8159, 26084⟩,
  ⟨2726, 2746, 23372, 23395, 8162, 26109⟩,
  ⟨2747, 2767, 23395, 23418, 8165, 26135⟩,
  ⟨2768, 2789, 23418, 23441, 8168, 26161⟩,
  ⟨2790, 2810, 23441, 23463, 8171, 26187⟩,
  ⟨2811, 2831, 23463, 23485, 8173, 26211⟩,
  ⟨2832, 2852, 23485, 23507, 8176, 26236⟩,
  ⟨2853, 2873, 23507, 23529, 8179, 26261⟩,
  ⟨2874, 2895, 23529, 23551, 8182, 26286⟩,
  ⟨2896, 2917, 23551, 23574, 8185, 26311⟩,
  ⟨2918, 2940, 23574, 23597, 8187, 26337⟩,
  ⟨2941, 2963, 23597, 23620, 8190, 26363⟩,
  ⟨2964, 2986, 23620, 23643, 8193, 26389⟩,
  ⟨2987, 3008, 23643, 23664, 8196, 26414⟩,
  ⟨3009, 3030, 23664, 23686, 8199, 26438⟩,
  ⟨3031, 3053, 23686, 23708, 8201, 26463⟩,
  ⟨3054, 3076, 23708, 23730, 8204, 26488⟩,
  ⟨3077, 3099, 23730, 23752, 8207, 26513⟩,
  ⟨3100, 3121, 23752, 23773, 8209, 26536⟩,
  ⟨3122, 3144, 23773, 23795, 8212, 26561⟩,
  ⟨3145, 3168, 23795, 23817, 8215, 26586⟩,
  ⟨3169, 3192, 23817, 23840, 8218, 26611⟩,
  ⟨3193, 3217, 23840, 23863, 8221, 26637⟩,
  ⟨3218, 3242, 23863, 23886, 8223, 26662⟩,
  ⟨3243, 3267, 23886, 23908, 8226, 26688⟩,
  ⟨3268, 3292, 23908, 23931, 8229, 26713⟩,
  ⟨3293, 3318, 23931, 23954, 8232, 26739⟩,
  ⟨3319, 3344, 23954, 23977, 8235, 26765⟩,
  ⟨3345, 3370, 23977, 24000, 8238, 26791⟩,
  ⟨3371, 3397, 24000, 24024, 8240, 26817⟩,
  ⟨3398, 3425, 24024, 24048, 8243, 26844⟩,
  ⟨3426, 3453, 24048, 24072, 8246, 26871⟩,
  ⟨3454, 3482, 24072, 24097, 8249, 26898⟩,
  ⟨3483, 3511, 24097, 24121, 8252, 26926⟩,
  ⟨3512, 3540, 24121, 24145, 8255, 26953⟩,
  ⟨3541, 3569, 24145, 24170, 8258, 26980⟩,
  ⟨3570, 3599, 24169, 24194, 8261, 27007⟩,
  ⟨3600, 3631, 24194, 24220, 8264, 27036⟩,
  ⟨3632, 3663, 24220, 24246, 8268, 27065⟩,
  ⟨3664, 3695, 24246, 24272, 8271, 27094⟩,
  ⟨3696, 3729, 24272, 24299, 8274, 27124⟩,
  ⟨3730, 3763, 24299, 24326, 8277, 27153⟩,
  ⟨3764, 3798, 24326, 24353, 8281, 27184⟩,
  ⟨3799, 3834, 24353, 24381, 8284, 27215⟩,
  ⟨3835, 3871, 24381, 24410, 8288, 27246⟩,
  ⟨3872, 3909, 24409, 24438, 8291, 27278⟩,
  ⟨3910, 3948, 24438, 24468, 8295, 27311⟩,
  ⟨3949, 3989, 24468, 24498, 8298, 27344⟩,
  ⟨3990, 4030, 24498, 24529, 8302, 27378⟩,
  ⟨4031, 4072, 24528, 24559, 8306, 27412⟩,
  ⟨4073, 4116, 24559, 24591, 8309, 27447⟩,
  ⟨4117, 4162, 24591, 24624, 8313, 27483⟩,
  ⟨4163, 4208, 24623, 24656, 8317, 27519⟩,
  ⟨4209, 4256, 24656, 24690, 8321, 27556⟩,
  ⟨4257, 4306, 24689, 24724, 8325, 27594⟩,
  ⟨4307, 4358, 24724, 24760, 8330, 27633⟩,
  ⟨4359, 4411, 24759, 24795, 8334, 27672⟩,
  ⟨4412, 4467, 24795, 24833, 8338, 27713⟩,
  ⟨4468, 4525, 24832, 24871, 8343, 27755⟩,
  ⟨4526, 4585, 24870, 24910, 8347, 27798⟩,
  ⟨4586, 4647, 24909, 24949, 8352, 27841⟩,
  ⟨4648, 4713, 24949, 24991, 8357, 27887⟩,
  ⟨4714, 4782, 24991, 25034, 8362, 27934⟩,
  ⟨4783, 4853, 25034, 25078, 8367, 27982⟩,
  ⟨4854, 4927, 25077, 25122, 8373, 28031⟩,
  ⟨4928, 5006, 25122, 25169, 8378, 28082⟩,
  ⟨5007, 5087, 25169, 25217, 8384, 28134⟩,
  ⟨5088, 5172, 25216, 25266, 8389, 28187⟩,
  ⟨5173, 5262, 25265, 25317, 8395, 28243⟩,
  ⟨5263, 5356, 25316, 25369, 8401, 28300⟩,
  ⟨5357, 5457, 25369, 25424, 8408, 28360⟩,
  ⟨5458, 5563, 25424, 25481, 8414, 28422⟩,
  ⟨5564, 5675, 25481, 25540, 8421, 28486⟩,
  ⟨5676, 5791, 25539, 25600, 8428, 28551⟩,
  ⟨5792, 5916, 25599, 25663, 8435, 28619⟩,
  ⟨5917, 6048, 25662, 25728, 8443, 28690⟩,
  ⟨6049, 6187, 25727, 25795, 8451, 28763⟩,
  ⟨6188, 6338, 25795, 25866, 8459, 28840⟩,
  ⟨6339, 6499, 25866, 25940, 8467, 28920⟩,
  ⟨6500, 6670, 25940, 26017, 8476, 29003⟩,
  ⟨6671, 6855, 26017, 26098, 8485, 29090⟩,
  ⟨6856, 7051, 26097, 26181, 8495, 29180⟩,
  ⟨7052, 7265, 26181, 26270, 8505, 29275⟩,
  ⟨7266, 7495, 26269, 26362, 8515, 29374⟩,
  ⟨7496, 7742, 26361, 26458, 8526, 29477⟩,
  ⟨7743, 8013, 26457, 26559, 8537, 29586⟩,
  ⟨8014, 8307, 26559, 26666, 8549, 29700⟩,
  ⟨8308, 8629, 26665, 26778, 8561, 29820⟩,
  ⟨8630, 8980, 26777, 26896, 8574, 29946⟩,
  ⟨8981, 9366, 26895, 27020, 8588, 30079⟩,
  ⟨9367, 9796, 27020, 27153, 8602, 30220⟩,
  ⟨9797, 10268, 27152, 27292, 8617, 30368⟩,
  ⟨10269, 10794, 27291, 27439, 8633, 30525⟩,
  ⟨10795, 11384, 27439, 27597, 8650, 30692⟩,
  ⟨11385, 12041, 27596, 27763, 8668, 30868⟩,
  ⟨12042, 12783, 27762, 27939, 8687, 31055⟩,
  ⟨12784, 13625, 27938, 28128, 8706, 31254⟩,
  ⟨13626, 14583, 28127, 28328, 8727, 31466⟩,
  ⟨14584, 15685, 28328, 28544, 8750, 31693⟩,
  ⟨15686, 16954, 28543, 28774, 8774, 31935⟩,
  ⟨16955, 18429, 28773, 29020, 8799, 32194⟩,
  ⟨18430, 20154, 29019, 29284, 8825, 32471⟩,
  ⟨20155, 22190, 29284, 29569, 8854, 32769⟩,
  ⟨22191, 24612, 29568, 29875, 8884, 33089⟩,
  ⟨24613, 27514, 29874, 30204, 8917, 33433⟩,
  ⟨27515, 31028, 30203, 30559, 8951, 33803⟩,
  ⟨31029, 32767, 30558, 30720, 8967, 33971⟩]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
private theorem checked : covers blocks 1000 32767 = true := by decide +kernel

/-- The finite analytic inequality required in the proof for the iterated divisor sum. -/
theorem analytic_bridge {n : ℕ} (hn : 1000 ≤ n) (ht : n < 32768) :
    let v := log (2058 + ((n : ℝ) - 1000) * log (2 * log n))
    891/500*v + 649/1000/v < 2*log n := covers_sound blocks checked hn (by omega)

#print axioms analytic_bridge
end IteratedSigma.Bridge

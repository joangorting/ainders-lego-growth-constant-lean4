module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_4 : checkGFRangeFast 288 360 = true := by decide +kernel
lemma gp_shard_4 : checkGPRangeFast 272 340 = true := by decide +kernel

end LegoMu.UBCert

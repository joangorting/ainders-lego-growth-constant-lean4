module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_3 : checkGFRangeFast 216 288 = true := by decide +kernel
lemma gp_shard_3 : checkGPRangeFast 204 272 = true := by decide +kernel

end LegoMu.UBCert

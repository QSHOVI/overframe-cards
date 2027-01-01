# 마스터 듀얼 컷신·카드 그림 설치 / 되돌리기 (무엇을 넣는지는 recipe.txt).  setup.ps1 on|off [-Game 게임폴더]
param([ValidateSet('on','off')][string]$Mode='on',[string]$Game='')
$ErrorActionPreference='Stop'
Add-Type -TypeDefinition @'
using System;using System.Collections.Generic;using System.IO;using System.IO.Compression;using System.Security.Cryptography;using System.Text;using System.Text.RegularExpressions;
public class Stop:Exception{public Stop(string m):base(m){}}
// plain LZMA decoder (the card pictures are packed with it): 5 header bytes, then the range coded stream
public class Lzma{
 byte[] s;int p,end;uint range=0xFFFFFFFF,code;int lc,lp,pb;
 public Lzma(byte[] src,int at,int len){s=src;end=at+len;int d=s[at];lc=d%9;d/=9;lp=d%5;pb=d/5;if(s[at]>=225)throw new Stop("게임 파일을 풀지 못했습니다.");p=at+6;for(int k=0;k<4;k++)code=code<<8|s[p++];}
 static ushort[] New(int n){ushort[] a=new ushort[n];for(int k=0;k<n;k++)a[k]=1024;return a;}
 void Norm(){if(range<1u<<24){if(p>=end)throw new Stop("게임 파일을 풀지 못했습니다.");range<<=8;code=code<<8|s[p++];}}
 int Bit(ushort[] m,int k){uint b=(range>>11)*m[k];int r;if(code<b){m[k]+=(ushort)((2048-m[k])>>5);range=b;r=0;}else{m[k]-=(ushort)(m[k]>>5);code-=b;range-=b;r=1;}Norm();return r;}
 int Tree(ushort[] m,int off,int bits){int v=1;for(int k=0;k<bits;k++)v=v<<1|Bit(m,off+v);return v-(1<<bits);}
 int Back(ushort[] m,int off,int bits){int v=1,o=0;for(int k=0;k<bits;k++){int b=Bit(m,off+v);v=v<<1|b;o|=b<<k;}return o;}
 class Len{public ushort[] Choice=New(2),Low=New(128),Mid=New(128),High=New(256);}
 int Length(Len l,int ps){if(Bit(l.Choice,0)==0)return Tree(l.Low,ps<<3,3);if(Bit(l.Choice,1)==0)return 8+Tree(l.Mid,ps<<3,3);return 16+Tree(l.High,0,8);}
 public byte[] Run(int n){
  byte[] o=new byte[n];int w=0,state=0;uint r0=0,r1=0,r2=0,r3=0;ushort[] lit=New(0x300<<(lc+lp)),match=New(192),rep=New(12),g0=New(12),g1=New(12),g2=New(12),r0l=New(192),slots=New(256),align=New(16),spec=New(128);Len a=new Len(),b=new Len();
  while(w<n){int ps=w&((1<<pb)-1),len;
   if(Bit(match,(state<<4)+ps)==0){
    int prev=w>0?o[w-1]:0,at=0x300*(((w&((1<<lp)-1))<<lc)+(prev>>(8-lc))),v=1;
    if(state>=7){int mb=o[w-(int)r0-1];do{int x=mb>>7&1;mb<<=1;int y=Bit(lit,at+((1+x)<<8)+v);v=v<<1|y;if(x!=y)break;}while(v<256);}
    while(v<256)v=v<<1|Bit(lit,at+v);
    o[w++]=(byte)v;state=state<4?0:state<10?state-3:state-6;continue;}
   if(Bit(rep,state)!=0){
    if(Bit(g0,state)==0){if(Bit(r0l,(state<<4)+ps)==0){state=state<7?9:11;o[w]=o[w-(int)r0-1];w++;continue;}}
    else{uint d;if(Bit(g1,state)==0)d=r1;else{if(Bit(g2,state)==0)d=r2;else{d=r3;r3=r2;}r2=r1;}r1=r0;r0=d;}
    len=Length(b,ps);state=state<7?8:11;
   }else{
    r3=r2;r2=r1;r1=r0;len=Length(a,ps);state=state<7?7:10;
    int slot=Tree(slots,Math.Min(len,3)<<6,6);
    if(slot<4)r0=(uint)slot;else{int k=(slot>>1)-1;r0=(uint)(2|slot&1)<<k;
     if(slot<14)r0+=(uint)Back(spec,(int)r0-slot,k);
     else{uint v=0;for(int j=0;j<k-4;j++){range>>=1;uint t=0;if(code>=range){code-=range;t=1;}Norm();v=v<<1|t;}r0+=v<<4;r0+=(uint)Back(align,0,4);}}
    if(r0==0xFFFFFFFF)break;}
   len+=2;if(r0>=w||len>n-w)throw new Stop("게임 파일을 풀지 못했습니다.");for(;len>0;len--){o[w]=o[w-(int)r0-1];w++;}}
  if(w!=n)throw new Stop("게임 파일을 풀지 못했습니다.");return o;}
}
public static class Cutin{
 static List<int> Cards=new List<int>(); const string Table="60c98f0d",List="868ffd0e",Over="99f84cce",Donor="f764d6b7";
 static uint B4(byte[] d,long p){return (uint)(d[p]<<24|d[p+1]<<16|d[p+2]<<8|d[p+3]);}
 static long B8(byte[] d,long p){return (long)((ulong)B4(d,p)<<32|B4(d,p+4));}
 static void W4(List<byte> o,uint v){o.Add((byte)(v>>24));o.Add((byte)(v>>16));o.Add((byte)(v>>8));o.Add((byte)v);}
 static void W8(List<byte> o,long v){W4(o,(uint)(v>>32));W4(o,(uint)v);}
 static byte[] Lz4(byte[] s,int i,int L,int n){
  byte[] o=new byte[n];int w=0,e=i+L;
  while(i<e){int t=s[i++],l=t>>4,b;if(l==15)do{b=s[i++];l+=b;}while(b==255);
   Array.Copy(s,i,o,w,l);i+=l;w+=l;if(i>=e)break;
   int q=s[i]|s[i+1]<<8;i+=2;int m=t&15;if(m==15)do{b=s[i++];m+=b;}while(b==255);
   for(m+=4;m>0;m--){o[w]=o[w-q];w++;}}
  if(w!=n)throw new Stop("게임 파일을 풀지 못했습니다.");return o;}
 static byte[] Dec(uint k,byte[] s,int i,int c,int u){
  if(k==0){byte[] o=new byte[u];Array.Copy(s,i,o,0,u);return o;}
  if(k==1)return new Lzma(s,i,c).Run(u);
  if(k==2||k==3)return Lz4(s,i,c,u);
  throw new Stop("모르는 압축 방식입니다. 게임이 업데이트된 것 같습니다.");}
 static int HeadEnd(byte[] h){int z=Array.IndexOf(h,(byte)0)+5;z=Array.IndexOf(h,(byte)0,z)+1;return Array.IndexOf(h,(byte)0,z)+1;}
 class Node{public long At,Size;public uint Flag;public string Name;}
 static byte[] Open(byte[] f,out List<Node> nodes){
  int z=HeadEnd(f);int c=(int)B4(f,z+8),u=(int)B4(f,z+12);uint fl=B4(f,z+16);int p=(z+20+15)&~15;byte[] info;
  if((fl&0x80)!=0)info=Dec(fl&63,f,f.Length-c,c,u);else{info=Dec(fl&63,f,p,c,u);p+=c;}
  if((fl&0x200)!=0)p=(p+15)&~15;
  int q=16;uint n=B4(info,q);q+=4;MemoryStream m=new MemoryStream();
  for(;n>0;n--){int us=(int)B4(info,q),cs=(int)B4(info,q+4);uint k=(uint)(info[q+8]<<8|info[q+9])&63;q+=10;byte[] b=Dec(k,f,p,cs,us);m.Write(b,0,us);p+=cs;}
  nodes=new List<Node>();n=B4(info,q);q+=4;
  for(;n>0;n--){Node d=new Node();d.At=B8(info,q);d.Size=B8(info,q+8);d.Flag=B4(info,q+16);q+=20;int e=Array.IndexOf(info,(byte)0,q);d.Name=Encoding.UTF8.GetString(info,q,e-q);q=e+1;nodes.Add(d);}
  return m.ToArray();}
 static byte[] Pack(byte[] src,byte[] part,Node nd){
  int z=HeadEnd(src);uint fl=B4(src,z+16);List<byte> i=new List<byte>(new byte[16]);W4(i,1);W4(i,(uint)part.Length);W4(i,(uint)part.Length);i.Add(0);i.Add(0x40);W4(i,1);W8(i,0);W8(i,part.Length);W4(i,nd.Flag);i.AddRange(Encoding.UTF8.GetBytes(nd.Name));i.Add(0);
  int ip=(z+20+15)&~15,st=ip+i.Count;if((fl&0x200)!=0)st=(st+15)&~15;
  List<byte> o=new List<byte>();for(int k=0;k<z;k++)o.Add(src[k]);W8(o,(long)st+part.Length);W4(o,(uint)i.Count);W4(o,(uint)i.Count);W4(o,fl&~63u);
  while(o.Count<ip)o.Add(0);o.AddRange(i);while(o.Count<st)o.Add(0);o.AddRange(part);return o.ToArray();}
 static int CountAt(byte[] s){
  int found=-1;for(int n=100;n<20000&&s.Length-4*n-4>0;n++){int p=s.Length-4*n-4;if(BitConverter.ToInt32(s,p)!=n)continue;
   bool ok=true;for(int k=p+4;k<s.Length&&ok;k+=4){int v=BitConverter.ToInt32(s,k);ok=v>0&&v<200000;}
   if(ok){if(found>=0)throw new Stop("컷신 명단을 읽지 못했습니다.");found=p;}}
  if(found<0)throw new Stop("컷신 명단 모양이 달라졌습니다. 게임이 업데이트된 것 같습니다.");return found;}
 static bool InTable(byte[] f,int card){List<Node> n;byte[] s=Open(f,out n);for(int k=CountAt(s)+4;k<s.Length;k+=4)if(BitConverter.ToInt32(s,k)==card)return true;return false;}
 static bool AnyInTable(byte[] f){foreach(int c in Cards)if(InTable(f,c))return true;return false;}
 // the table plus or minus our cards; the card numbers are the last thing in it
 static byte[] Edit(byte[] f,bool add){
  List<Node> n;byte[] s=Open(f,out n);int at=CountAt(s);long data=B8(s,32),want=s.Length-data;int hit=-1;
  for(int p=48;p+12<=data&&p+12<=s.Length;p+=4){long o=BitConverter.ToInt64(s,p);uint z=BitConverter.ToUInt32(s,p+8);if(o>0&&o<want&&o+z==want){if(hit>=0)throw new Stop("컷신 명단을 읽지 못했습니다.");hit=p;}}
  if(hit<0||n.Count!=1)throw new Stop("컷신 명단을 읽지 못했습니다.");
  List<int> all=new List<int>();for(int k=at+4;k<s.Length;k+=4)all.Add(BitConverter.ToInt32(s,k));int was=all.Count;
  if(add){foreach(int c in Cards)if(!all.Contains(c))all.Add(c);}else all.RemoveAll(delegate(int c){return Cards.Contains(c);});
  if(all.Count==was)return f;
  byte[] r=new byte[at+4+4*all.Count];Array.Copy(s,r,at+4);for(int k=0;k<all.Count;k++)BitConverter.GetBytes(all[k]).CopyTo(r,at+4+4*k);
  BitConverter.GetBytes(all.Count).CopyTo(r,at);BitConverter.GetBytes((uint)(BitConverter.ToUInt32(s,hit+8)+4*(all.Count-was))).CopyTo(r,hit+8);
  List<byte> len=new List<byte>();W8(len,r.Length);len.CopyTo(r,24);return Pack(f,r,n[0]);}
 // the game ships its table compressed, Pack() does not compress
 static bool Packed(byte[] f){return (B4(f,HeadEnd(f)+16)&63)==0;}
 // the game's own file with the same content, if this or another of our packs kept it
 static byte[] Native(byte[] f,string keep){
  List<Node> n;string want=Sha(Open(f,out n)),tag=Path.GetFileName(keep),root=Path.GetDirectoryName(Path.GetDirectoryName(keep));
  foreach(string d in Directory.GetDirectories(root,"*-cutin")){string p=d+"\\"+tag+"\\"+Table;if(!File.Exists(p))continue;
   try{byte[] b=File.ReadAllBytes(p);if(!Packed(b)&&Sha(Open(b,out n))==want)return b;}catch(Exception){}}      // an unreadable copy is no candidate
  return f;}
 // the list of overframe cards (pairs of 16-bit numbers in a text asset) plus ours; the longer text goes to the end of the file
 static byte[] OverAdd(byte[] f,List<int> cards){
  List<Node> n;byte[] s=Open(f,out n);long data=B8(s,32);byte[] nm=Encoding.ASCII.GetBytes("of_card_asset");int at=-1,hit=-1,len=0;
  for(int p=(int)data;p+24<=s.Length;p++){if(BitConverter.ToInt32(s,p)!=nm.Length)continue;bool ok=true;for(int k=0;k<nm.Length&&ok;k++)ok=s[p+4+k]==nm[k];if(!ok)continue;
   int l=BitConverter.ToInt32(s,p+20);for(int h=48;h+12<=data;h+=4)if(BitConverter.ToInt64(s,h)==p-data&&BitConverter.ToUInt32(s,h+8)==24+l){if(hit>=0)throw new Stop("오버프레임 명단을 읽지 못했습니다.");hit=h;at=p;len=l;}}      // the file may hold an old copy nothing points to
  if(hit<0||n.Count!=1)throw new Stop("오버프레임 명단 모양이 달라졌습니다. 게임이 업데이트된 것 같습니다.");
  int q=at+20;if(len<4||len%4!=0||q+4+len>s.Length)throw new Stop("오버프레임 명단을 읽지 못했습니다.");
  List<byte> t=new List<byte>();for(int k=0;k<len;k++)t.Add(s[q+4+k]);
  foreach(int c in cards){bool has=false;for(int k=0;k<t.Count;k+=4)if((t[k]|t[k+1]<<8)==c)has=true;if(!has)for(int k=0;k<2;k++){t.Add((byte)c);t.Add((byte)(c>>8));}}
  if(t.Count==len)return f;
  List<byte> r=new List<byte>(s);while(r.Count%16!=0)r.Add(0);int to=r.Count;for(int k=at;k<q;k++)r.Add(s[k]);r.AddRange(BitConverter.GetBytes(t.Count));r.AddRange(t);
  byte[] o=r.ToArray();BitConverter.GetBytes((long)(to-data)).CopyTo(o,hit);BitConverter.GetBytes((uint)(24+t.Count)).CopyTo(o,hit+8);List<byte> z=new List<byte>();W8(z,o.Length);z.CopyTo(o,24);return Pack(f,o,n[0]);}
 static string Nm(string k){return k.Substring(0,2)+"/"+k;}
 static Match Entry(string j,string k){return Regex.Match(j,"\\{\"assetName\":\""+Nm(k)+"\",\"version\":\"([^\"]*)\",\"bytes\":\\d+,\"crc\":\"[0-9a-f]*\"\\}");}
 static string Line(string k,string ver,byte[] b){return "{\"assetName\":\""+Nm(k)+"\",\"version\":\""+ver+"\",\"bytes\":"+b.Length+",\"crc\":\""+Sha(b)+"\"}";}
 static byte[] Listing(byte[] f,Dictionary<string,byte[]> files){
  string j=Encoding.UTF8.GetString(f);Match d=Entry(j,Donor);if(!d.Success)throw new Stop("게임 파일 목록 모양이 달라졌습니다.");
  foreach(KeyValuePair<string,byte[]> x in files){Match m=Entry(j,x.Key);
   if(m.Success)j=j.Substring(0,m.Index)+Line(x.Key,m.Groups[1].Value,x.Value)+j.Substring(m.Index+m.Length);
   else{if(x.Key==Table||!Regex.IsMatch(j.Substring(Math.Max(0,j.Length-20)),"\\}\\]\\}\\s*$"))throw new Stop("게임 파일 목록 모양이 달라졌습니다.");int e=j.LastIndexOf("]}");j=j.Substring(0,e)+","+Line(x.Key,d.Groups[1].Value,x.Value)+j.Substring(e);}}
  return Encoding.UTF8.GetBytes(j);}
 // the list without our changes; other packs and the game may have changed the rest of it, so only our own lines are touched
 static byte[] Strip(byte[] f,Dictionary<string,string> was,string backup){
  string j=Encoding.UTF8.GetString(f),old=File.Exists(backup)?File.ReadAllText(backup):"";
  foreach(KeyValuePair<string,string> x in was){if(x.Key==List||x.Key==Table)continue;Match m=Entry(j,x.Key);if(!m.Success||!m.Value.Contains(x.Value))continue;
   Match o=Entry(old,x.Key);int a=m.Index,e=a+m.Length;if(!o.Success){if(j[a-1]==',')a--;else if(j[e]==',')e++;}
   j=j.Substring(0,a)+o.Value+j.Substring(e);}
  return Encoding.UTF8.GetBytes(j);}
 public static string Sha(byte[] b){using(SHA256 h=SHA256.Create())return BitConverter.ToString(h.ComputeHash(b)).Replace("-","").ToLower();}
 static Dictionary<string,byte[]> Make(string here,Func<string,string> path){
  MemoryStream m=new MemoryStream();using(GZipStream g=new GZipStream(File.OpenRead(here+"\\art.bin.gz"),CompressionMode.Decompress))g.CopyTo(m);
  byte[] art=m.ToArray();List<byte[]> src=new List<byte[]>();Dictionary<string,byte[]> r=new Dictionary<string,byte[]>();MemoryStream o=null;string name=null,sha=null;
  Action done=delegate{if(name==null)return;byte[] b=o.ToArray();if(Sha(b)!=sha)throw new Stop("게임 파일이 만들 때와 다릅니다(게임 업데이트, 또는 같은 카드를 바꾼 다른 모드).");r[name]=b;};
  foreach(string l in File.ReadAllLines(here+"\\recipe.txt")){string[] a=l.Split(' ');
   if(a[0]=="src"){if(!File.Exists(path(a[1])))throw new Stop("필요한 게임 파일("+a[1]+")이 없습니다. 게임에서 데이터를 모두 받은 뒤 다시 해 주세요.");List<Node> n;src.Add(Open(File.ReadAllBytes(path(a[1])),out n));}
   else if(a[0]=="id"||a[0]=="card"||a[0]=="over")continue;
   else if(a[0]=="out"||a[0]=="rep"){done();name=a[1];sha=a[2];o=new MemoryStream();}
   else{int k=int.Parse(a[0]),at=int.Parse(a[1]),len=int.Parse(a[2]);byte[] s=k<0?art:src[k];if(at+len>s.Length)throw new Stop("게임 파일이 만들 때와 다릅니다.");o.Write(s,at,len);}}
  done();return r;}
 static void Put(string p,byte[] b){Directory.CreateDirectory(Path.GetDirectoryName(p));string t=p+".tmp";try{File.WriteAllBytes(t,b);
   for(int i=0;;i++)try{if(File.Exists(p))File.Replace(t,p,null);else File.Move(t,p);return;}catch(IOException){if(i==15)throw;System.Threading.Thread.Sleep(200);}      // a virus scanner may hold a fresh file for a moment
  }catch{File.Delete(t);throw;}}
 // data: ...\LocalData\<account>\0000   keep: where the untouched files and our record stay
 public static string Run(string mode,string here,string data,string keep){
  Func<string,string> path=delegate(string k){return data+"\\"+k.Substring(0,2)+"\\"+k;};
  string[] recipe=File.ReadAllLines(here+"\\recipe.txt");Cards.Clear();foreach(string l in recipe)if(l.StartsWith("card "))Cards.Add(int.Parse(l.Substring(5)));
  string rec=keep+"\\record.txt";Dictionary<string,string> was=new Dictionary<string,string>();
  if(File.Exists(rec))foreach(string l in File.ReadAllLines(rec)){string[] a=l.Split(' ');was[a[0]]=a[1];}
  Func<string,bool> ours=delegate(string k){return was.ContainsKey(k)&&File.Exists(path(k))&&Sha(File.ReadAllBytes(path(k)))==was[k];};
  if(!File.Exists(path(Table))||!File.Exists(path(List)))throw new Stop("컷신 명단 파일이 없습니다. 게임에서 데이터를 모두 받은 뒤 다시 해 주세요.");
  Dictionary<string,byte[]> now=new Dictionary<string,byte[]>();
  if(mode=="off"){
   if(was.Count==0)return "설치한 기록이 없습니다. 아무것도 바꾸지 않았습니다.";
   byte[] tab=File.ReadAllBytes(path(Table));bool mine=Cards.Count>0&&AnyInTable(tab);
   if(mine&&!Packed(tab)){bool left=false;foreach(string k in was.Keys)if(k!=List&&k!=Table&&ours(k))left=true;
    if(left)throw new Stop("설치한 뒤 다른 모드가 컷신 명단을 또 바꿨습니다. 그 모드를 먼저 끄고 다시 해 주세요.");mine=false;}      // none left: the game now has its own cutscene for the card
   if(mine)now[Table]=Native(Edit(tab,false),keep);
   now[List]=Listing(Strip(File.ReadAllBytes(path(List)),was,keep+"\\"+List),now);
   foreach(string k in was.Keys)if(k!=List&&k!=Table&&ours(k))now[k]=File.Exists(keep+"\\"+k)?File.ReadAllBytes(keep+"\\"+k):null;
   Write(now,path);File.Delete(rec);return "원래대로 되돌렸습니다.";}
  foreach(string l in recipe)if(l.StartsWith("out ")){string k=l.Split(' ')[1];if(File.Exists(path(k))&&!ours(k))throw new Stop("이 카드의 컷신이 이미 있습니다(다른 모드, 또는 공식 컷신이 추가됨). 덮어쓰지 않았습니다.");}
  Func<string,string> clean=delegate(string k){return ours(k)?keep+"\\"+k:path(k);};      // the game's own version of a file, also when ours is in its place
  Dictionary<string,byte[]> files=Make(here,clean);List<int> over=new List<int>();foreach(string l in recipe)if(l.StartsWith("over "))over.Add(int.Parse(l.Substring(5)));
  if(over.Count>0){if(!File.Exists(clean(Over)))throw new Stop("오버프레임 명단 파일이 없습니다. 게임에서 데이터를 모두 받은 뒤 다시 해 주세요.");files[Over]=OverAdd(File.ReadAllBytes(clean(Over)),over);}
  Directory.CreateDirectory(keep);byte[] list=Strip(File.ReadAllBytes(path(List)),was,keep+"\\"+List);File.WriteAllBytes(keep+"\\"+List,list);
  List<string> theirs=new List<string>();foreach(string l in recipe)if(l.StartsWith("rep "))theirs.Add(l.Split(' ')[1]);if(over.Count>0)theirs.Add(Over);
  foreach(string k in theirs)if(!ours(k)){if(File.Exists(path(k)))File.Copy(path(k),keep+"\\"+k,true);else File.Delete(keep+"\\"+k);}
  if(Cards.Count>0){byte[] tab=File.ReadAllBytes(path(Table));if(!Packed(tab))File.WriteAllBytes(keep+"\\"+Table,tab);files[Table]=tab=Edit(tab,true);
   foreach(int c in Cards)if(!InTable(tab,c))throw new Stop("컷신 명단을 바꾸지 못했습니다.");}
  files[List]=Listing(list,files);
  List<string> lines=new List<string>();foreach(KeyValuePair<string,byte[]> x in files)lines.Add(x.Key+" "+Sha(x.Value));
  string[] old=File.Exists(rec)?File.ReadAllLines(rec):null;File.WriteAllLines(rec,lines.ToArray());
  try{Write(files,path);}catch{if(old==null)File.Delete(rec);else File.WriteAllLines(rec,old);throw;}
  return "설치했습니다.";}
 // all or nothing: on any error every file goes back to what it was
 static void Write(Dictionary<string,byte[]> files,Func<string,string> path){
  Dictionary<string,byte[]> before=new Dictionary<string,byte[]>();
  try{foreach(KeyValuePair<string,byte[]> x in files){string p=path(x.Key);before[p]=File.Exists(p)?File.ReadAllBytes(p):null;if(x.Value==null)File.Delete(p);else{Put(p,x.Value);if(Sha(File.ReadAllBytes(p))!=Sha(x.Value))throw new Stop("파일이 제대로 써지지 않았습니다.");}}}
  catch{foreach(KeyValuePair<string,byte[]> x in before){if(x.Value==null)File.Delete(x.Key);else Put(x.Key,x.Value);}throw;}}
}
'@
function Find-Game {
    $roots=@()
    foreach($k in 'HKCU:\Software\Valve\Steam','HKLM:\SOFTWARE\WOW6432Node\Valve\Steam'){ $v=Get-ItemProperty $k -ErrorAction SilentlyContinue; if($v.SteamPath){$roots+=$v.SteamPath}; if($v.InstallPath){$roots+=$v.InstallPath} }
    foreach($r in @($roots)){ $f=Join-Path $r 'steamapps\libraryfolders.vdf'; if(Test-Path -LiteralPath $f){ foreach($m in [regex]::Matches([IO.File]::ReadAllText($f),'"path"\s+"([^"]+)"')){$roots+=$m.Groups[1].Value -replace '\\\\','\'} } }
    foreach($r in $roots){ $g=$r.Replace('/','\').TrimEnd('\')+'\steamapps\common\Yu-Gi-Oh!  Master Duel'; if([IO.Directory]::Exists("$g\LocalData")){return $g} }
}
try{
    if(Get-Process masterduel -ErrorAction SilentlyContinue){ throw [Stop]'마스터 듀얼이 켜져 있습니다. 게임을 끄고 다시 해 주세요.' }
    if(-not $Game){ $Game=Find-Game }
    if(-not $Game -or -not [IO.Directory]::Exists("$Game\LocalData")){ throw [Stop]'마스터 듀얼 폴더를 찾지 못했습니다. 설치 안내의 "게임 폴더를 못 찾을 때"를 봐 주세요.' }
    $pack=([IO.File]::ReadAllLines("$PSScriptRoot\recipe.txt")[0] -split ' ')[1]
    "게임 폴더: $Game"; $n=0; $bad=0
    foreach($a in [IO.Directory]::GetDirectories("$Game\LocalData")){
        if(-not [IO.Directory]::Exists("$a\0000")){continue}
        $n++; $id=[IO.Path]::GetFileName($a); $md5=[Security.Cryptography.MD5]::Create(); $tag=([BitConverter]::ToString($md5.ComputeHash([Text.Encoding]::UTF8.GetBytes($a.ToLower())))).Replace('-','').Substring(0,8)
        try{ "계정 폴더 ${id}: "+[Cutin]::Run($Mode,$PSScriptRoot,"$a\0000","$env:LOCALAPPDATA\$pack\$id-$tag") }
        catch{ $bad++; $e=$_.Exception; while($e.InnerException){$e=$e.InnerException}; "계정 폴더 ${id}: 안 됨 - "+$e.Message }
    }
    if(-not $n){ throw [Stop]'게임 데이터가 없습니다. 게임을 한 번 켜서 데이터를 받은 뒤 다시 해 주세요.' }
    if($bad){exit 1}
}catch{ $e=$_.Exception; while($e.InnerException){$e=$e.InnerException}; '안 됨 - '+$e.Message; exit 1 }

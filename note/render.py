import io,fitz,os,math
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
import matplotlib
matplotlib.use("Agg")
matplotlib.rcParams.update({'mathtext.fontset':'stix','pdf.fonttype':42})
from matplotlib.mathtext import math_to_image
from matplotlib.font_manager import FontProperties
for key,src in [('D','dejavu/DejaVuSans'),('DB','dejavu/DejaVuSans-Bold'),('R','artifacts/lora/Lora_400Regular'),('B','artifacts/lora/Lora_700Bold'),('I','artifacts/inter/Inter_700Bold'),('M','dejavu/DejaVuSansMono')]:
 pdfmetrics.registerFont(TTFont(key,'/usr/share/fonts/truetype/'+src+'.ttf'))
pdfmetrics.registerFontFamily('D',normal='D',bold='DB')
W,H=A4
m=45; width=W-2*m
ink='#152C40'; main='#152536'; teal='#006E69'; faint='#627382'; light='#EAF5F3';line='#D1DFDF'
c=Canvas('base.pdf',pagesize=A4)
c.setTitle('Diez primos en coberturas impares distintas · Erdős 7')
c.setAuthor('Nota de investigación asistida por OpenAI · 29 de diciembre de 2026')
eqs=[];pg=0
def txt(x,yy,s,font='D',size=10,cl=ink,al='l'):
 c.setFont(font,size); c.setFillColor(HexColor(cl))
 (c.drawString if al=='l' else c.drawRightString)(x,H-yy,s)
def rule(yy,col=line,x=m,x2=W-m):
 c.setStrokeColor(HexColor(col));c.setLineWidth(.75);c.line(x,H-yy,x2,H-yy)
def page(cat,title,sub):
 global y,pg
 if pg:end()
 pg+=1
 txt(m,35,'ERDŐS  7    /    COBERTURAS IMPARES', 'I',8.8,teal)
 txt(W-m,35,'29 DIC 2026     /     '+cat,'I',8.4,faint,'r')
 rule(46)
 txt(m,84,title,'B',23)
 txt(m,105,sub,'D',10.1,faint)
 y=123
def end():
 print('Page',pg,'end',round(y,1),'room',round(780-y,1))
 rule(793)
 txt(m,811,'BORRADOR PARA REVISIÓN    ·    PRUEBA ASISTIDA POR CÁLCULO','I',7.8,faint)
 txt(W-m,811,f'{pg:02d}    /    08','I',8.2,teal,'r')
 c.showPage()
def p(s,size=10.85,gap=9,cl=main):
 global y
 par=Paragraph(s, ParagraphStyle('p',fontName="D",fontSize=size,textColor=HexColor(cl),leading=size*1.43))
 _,h=par.wrap(width,1000);par.drawOn(c,m,H-y-h);y+=h+gap
def h(s):
 global y
 y+=15;txt(m,y,s,'I',12.7,teal);y+=8
def eq(s,sz=14,pad=6):
 global y
 f=io.BytesIO()
 math_to_image('$'+s+'$',f,format='pdf',color=ink,prop=FontProperties(size=sz))
 d=fitz.open('pdf',f.getvalue());r=d[0].rect
 w=min(width-6,r.width);hei=r.height*w/r.width
 y+=1
 eqs.append((pg-1,fitz.Rect((W-w)/2,y,(W+w)/2,y+hei),d))
 y+=hei+pad
def panel(s,sz=10.6):
 global y
 par=Paragraph(s,ParagraphStyle('p',fontName='D',fontSize=sz,textColor=HexColor(ink),leading=sz*1.45))
 _,h=par.wrap(width-28,1000)
 c.setFillColor(HexColor(light));c.rect(m,H-y-h-20,width,h+20,fill=1,stroke=0)
 c.setFillColor(HexColor(teal));c.rect(m,H-y-h-20,2.3,h+20,fill=1,stroke=0)
 par.drawOn(c,m+14,H-y-h-10);y+=h+30
def table(rows,xx):
 global y
 for i,row in enumerate(rows):
  if i==0:
   c.setFillColor(HexColor(ink));c.rect(m,H-y-23,width,23,fill=1,stroke=0)
  elif i%2:
   c.setFillColor(HexColor('#F0F6F6'));c.rect(m,H-y-23,width,23,fill=1,stroke=0)
  for j,(x,s) in enumerate(zip(xx,row)):
   txt(m+x,y+15,s,'I' if i==0 else ('M' if j>=2 else 'D'),9.2,('#FFFFFF' if i==0 else ink))
  y+=23
 rule(y);y+=10
def ref(label,url):
 return '<link color="'+teal+'" href="'+url+'"><u>'+label+'</u></link>'
page('RESULTADO','Diez primos en coberturas impares','Una demostración asistida por cálculo para el caso de exponentes arbitrarios')
panel('<b>Proposición sometida a revisión.</b> Sea una familia finita de clases de congruencia que cubre todos los enteros. Supongamos que sus módulos son impares, distintos dos a dos y mayores que uno. Si Q es su mínimo común múltiplo, entonces Q tiene al menos diez factores primos distintos.')
eq(r'\omega(Q)\geq 10.',21,9)
p('El argumento combina una reducción por dígitos, una estimación de la densidad que sobrevive en cada primo y certificados enteros. La revisión anterior dejaba una rama abierta. Aquí se distinguen las posiciones de 135 y 225 dentro de la cuadrícula de 3 y 5. Una última separación por la posición de los módulos asociados a 49 resuelve los casos que permanecen.')
h('Resultado de los controles')
table([['Cálculo','Familias','Máximo redondeado'],['Primer filtro, seis formas','6 formas','0,999983978'],['Ramas con pesos fijos','1 900','0,999999980'],['Dos ramas con proyecciones','2','0,999997184'],['Última rama, tras subdividir','868','0,999999610']],[10,248,357])
p('Cada número de la última columna es una cota superior para el cociente entre un coste y una reserva positiva. Alcanzar una cobertura exigiría un cociente de al menos uno en alguna rama. Las comparaciones usan fracciones e intervalos enteros redondeados hacia arriba. El máximo exacto de los cocientes exportados es 9 120 124 813 / 9 120 125 000. La diferencia entre el numerador y el denominador es 187.')
h('Qué se afirma y qué queda abierto')
p('El teorema de nueve primos de Michael Schroeder es el antecedente directo. La reducción descrita en la página 2 permite tratar simultáneamente todos los rangos hasta nueve, sin invocar ese teorema. Este resultado seguiría permitiendo una cobertura con diez o más factores primos.')
p('<b>Estado de verificación.</b> El argumento de estas páginas y la ejecución de los programas constituyen una propuesta de prueba computacional. Lean comprueba partes de la cadena y comparaciones numéricas exportadas. La vinculación universal entre una cobertura y las tablas todavía requiere una demostración formal. No se ha obtenido una revisión independiente.',10)
p('Paquete de reproducción adjunto · Lean 4.28.0, Python, NumPy y C++17.',9.3,0,faint)
page('REDUCCIÓN','El perfil mínimo y las seis formas','La compresión conserva cada vector de exponentes, incluso con coordenadas inactivas.')
h('1   Compresión de alfabetos')
p('Ordenemos los primos del período. El teorema chino del resto identifica una clase de módulo m con una caja que fija, en cada primo p, los primeros vₚ(m) dígitos, leyendo desde el menos significativo. Dos módulos diferentes tienen diferentes vectores de profundidades. Se cubre todo el producto finito de palabras hasta las profundidades máximas.')
p('Con hasta nueve primos podemos reemplazar cada alfabeto por el menor situado en la misma posición de la lista siguiente y completar con coordenadas de profundidad cero.')
eq(r'(3,5,7,11,13,17,19,23,29).',16)
p('Inyectamos los dígitos pequeños en los grandes. Una preimagen es vacía o fija los mismos números de dígitos. Después de omitir las vacías sigue habiendo una cobertura. Basta excluir las cajas de este único perfil. El archivo Bridge11.lean demuestra también la implicación inversa.')
h('2   Cuadrícula inicial')
p('Trabajamos en las coordenadas de 3 y 5 con área medida en unidades de 1/45. Cada celda está dada por una fila módulo 9 y una columna módulo 5. Las filas están agrupadas por su residuo módulo 3. Suprimimos una rama por el módulo 3, una de las seis filas restantes por 9 y una columna por 5. Quedan dos ramas con dos y tres filas respectivamente, y cuatro columnas.')
p('Suprimimos por 15 un bloque formado por una rama y una columna. Por 45 suprimimos una celda adicional. Si una marca no existe o no toca la parte conservada, podemos elegir una supresión ficticia. Todo punto conservado sigue necesitando cobertura. Las permutaciones de filas dentro de las ramas y de columnas permiten fijar la columna del 15 en cero y reducir las opciones a seis formas.')
eq(r'(d,r,c)\in\{(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1)\}.',12.7)
p('Aquí d es la rama del 15, y (r,c) la celda del 45. Se numeran las filas de 0 a 4 y las columnas de 0 a 3. Llamamos G a las celdas que quedan. Los siete bloques activos se numeran en orden lexicográfico de rama y columna.')
h('3   Las marcas de cada cofactor')
p('Para n &gt; 1 formado por los siete primos posteriores, los módulos 3n, 9n, 5n y 15n fijan una rama, fila, columna y bloque. Su índice es ξ = 140b + 28r + 7c + t, entre 0 y 279. Escribimos hₛ(ξ) para el número de incidencias en la celda s. Completamos con marcas ficticias donde sea necesario. Un módulo ausente nunca reduce el mayorante al completarlo.')
page('PRESUPUESTOS','Dónde se pierde área de la cuadrícula','Dos franjas locales sustituyen parte de la pérdida global presupuestada.')
h('4   Cajas apoyadas en 3 y 5')
p('Las potencias puras desde 27 quitan franjas horizontales con anchura total a lo sumo 1/2, distribuida entre cinco filas. Las potencias desde 25 y sus triples quitan franjas verticales con dos presupuestos de 1/4, uno entre columnas y otro entre bloques. En unidades de celda, las dos series son 1/3 + 1/9 + … = 1/2 y 1/5 + 1/25 + … = 1/4. Se completa cada presupuesto con marcas ficticias.')
p('En una celda, ampliamos las uniones de las franjas hasta las fracciones x e y presupuestadas en cada eje. Las ampliaciones se realizan por separado en cada celda. Se pueden usar dígitos adicionales uniformes o subpesos fraccionarios en los últimos átomos. La región restante es un producto de lados 1−x y 1−y.')
p('Quedan cajas mixtas con exponentes de 3 y 5 al menos 2 y 1, respectivamente, salvo el 45 que ya se suprimió. Su área total en estas unidades está acotada por')
eq(r'\sum_{i,j\geq 0}3^{-i}5^{-j}-1=\frac{3}{2}\frac54-1=\frac78.'.replace(r'\frac54',r'\frac{5}{4}').replace(r'\frac78',r'\frac{7}{8}'),15)
h('5   Refinamiento en la última rama')
p('El módulo 135 = 27 · 5 fija una franja horizontal de anchura 1/3 dentro de una sola celda. Una vez elegida esa celda aumentamos allí x en 1/3. El 225 = 9 · 25 fija una franja vertical de altura 1/5 en una sola celda. Si también la observamos, aumentamos allí y en 1/5. Cuando una de estas clases falta o cae fuera de G, una franja ficticia sigue siendo válida. Si hay solapamiento se amplía la unión hasta la medida asignada.')
eq(r'B_0=\frac{105}{120},\qquad B_1=B_0-\frac{1}{3}=\frac{65}{120},\qquad B_2=B_1-\frac{1}{5}=\frac{41}{120}.',15)
p('El índice de B indica cuántas de las dos marcas se han observado en ese orden. La cota se aplica a la unión de los otros módulos mixtos. El lema budget cuenta las cajas en planos finitos de alturas arbitrarias y prueba estas tres cotas en Lean.')
h('6   Reserva de masa')
p('Para pesos por celda entre cero y uno, la masa libre ponderada es al menos la cantidad siguiente, pues una unidad de área borrada por las cajas restantes puede costar a lo sumo una unidad de masa.')
eq(r'R(w)=\sum_{s\in G} w_s(1-x_s)(1-y_s)-B_i.',16)
p('Al observar una franja desaparece su cargo global y se recalculan tanto la reserva como la distribución de las capas. Descontar únicamente su área del cargo global sería incorrecto.',9.8)
page('DISTORSIÓN','Una condición necesaria en cada punto libre','Fijado un punto de las dos primeras coordenadas, las clases activas cubren la fibra restante.')
h('7   Masa viva y coste de primer impacto')
p('Escribimos Zₙ para el número de clases activas cuyo cofactor después de retirar 3 y 5 es n. Hay a lo sumo una por cada par de exponentes de 3 y 5. Completamos la clase de cofactor puro para que Zₙ ≥ 1. Cada ampliación usada en los cálculos domina la carga real. Procesamos en orden los siete primos restantes con tres elecciones de topes.')
eq(r'P=(7,11,13,17,19,23,29),\quad K=(k,4,4,6,8,12,16),\quad k\in\{1,2,3\}.',13)
p('Agrupamos las clases por su último primo p. Dados los dígitos anteriores, sea Y una cota de la suma de las medidas de los prefijos prohibidos en p. Con c = (p−1)/(p−1−Kₚ) cobramos por unidad de masa entrante')
eq(r'D=\max(0,1-c+cY).',15)
p('Distribuimos máx(0,1−D) uniformemente sobre el complemento real. Si esta masa es positiva, Y &lt; 1 y la densidad resultante es a lo sumo c. Si es cero, el coste es al menos uno. Como una cobertura no deja masa al final, el coste acumulado debe ser al menos uno.')
h('8   Comparación anidada')
p('En una coordenada anterior r, un prefijo de longitud a positiva tiene masa a lo sumo cᵣ/rᵃ por unidad entrante. Para una función convexa creciente aplicada a una suma de indicadores de pesos positivos, incorpórenlos por profundidad creciente. El incremento cuando un indicador vale uno es mayor si se suponen presentes todos los anteriores. Sumando se obtiene la esperanza bajo indicadores anidados que saturan sus cotas. Los de profundidad cero están siempre presentes en la masa conservada.')
p('Se empieza en la última coordenada anterior, condicionando en las anteriores a ella. Sustituida esa coordenada por la ley anidada, sus pesos dejan de depender de la historia. El promedio de las funciones convexas y crecientes sigue siendo convexo y creciente. Se repite en orden inverso. Obtenemos variables independientes Tᵣ con P(Tᵣ ≥ a) = cᵣ/rᵃ para a ≥ 1. En el modelo ordinario la masa total es uno. La página siguiente afina el átomo cero en 7.')
h('9   Separar las potencias del primo actual')
p('Sea L el conjunto de productos de primos anteriores con exponentes desde cero hasta Tᵣ. Sea m su tamaño. Escribimos Hⱼ(z) = máx(0,z−j). Las cantidades (p−1)/pᵉ suman uno. Aplicar Jensen al coste en p da el mayorante')
eq(r'\frac{1}{p-1-K_p}\,\mathbb{E}\sum_{e\geq1}\frac{p-1}{p^e}H_{K_p}\!\left(\sum_{d\in L} Z_{dp^e}\right).',14)
p('Se puede truncar toda suma no negativa y tomar límites por monotonía. Los momentos geométricos de las páginas 5 y 6 garantizan finitud.',9.6)
page('PRECIOS','Descuento en 7 y reparto por cofactor','Los topes posteriores no cambian cuando mezclamos las tres elecciones de k.')
h('10   El átomo cero')
p('En una celda s, h cuenta las marcas de 7 y g las de 49 si esa posición se observó, o cero en otro caso. El presupuesto en 7 se amplía al menos hasta α = 1/6 + h/7 + g/49. Esto es admisible porque las clases puras completadas aportan 1/6 y las marcas completadas aportan las demás unidades. Usamos el máximo entre el presupuesto real y α. La masa que se transmite es a lo sumo mín(1,c₇(1−α)).')
p('Esta cota está por encima de c₇/7 incluso con h = g = 4. En la comparación anidada mantenemos los átomos de profundidad positiva y multiplicamos el átomo cero ordinario por')
eq(r'\gamma_{k,s}=1-\frac{\max(0,42h+6g+49(1-k))}{49(6-k)-42}.',15)
p('Esto acota los cargos posteriores. El cargo en 7 se conserva entero. Se requiere únicamente que los costes posteriores sean no negativos, crecientes y convexos en la carga al efectuar la comparación.')
h('11   Parte constante y precios no negativos')
p('Pongamos K = Kₚ. Para m ≥ K, la bisagra de la suma vale m−K más la suma de H₁(Z) sobre los m términos. Para m &lt; K escribimos K = lm + b, con 0 ≤ b &lt; m. Al cofactor d = 1 se le asigna Hₗ. A cada cofactor restante le corresponde')
eq(r'(1-f)H_l+fH_{l+1},\qquad f=b/(m-1)\quad(m>1).',14)
p('Con m = 1 se asigna a la única carga la bisagra de umbral K. Los precios son no negativos y dominan la carga menos el umbral medio. Como los umbrales medios suman K, la suma de esos precios domina la bisagra conjunta.')
eq(r'd_k=\sum_p\frac{\mathbb{E}_{\rm ord}(m-K_p)_+}{p-1-K_p},\qquad \mathbb{E}_{\rm ord}m=\prod_{r<p}\left(1+\frac{c_r}{r-1}\right).',14)
p('La parte constante se acota con la ley ordinaria que domina la ley descontada, y se resta antes de dividir por 1−dₖ, positivo según la aritmética racional. Para evaluar dₖ basta el primer momento y la corrección finita de estados m &lt; K. Cada desigualdad normalizada exige coste al menos uno por punto libre. Sumamos con pesos wₖ,ₛ ≥ 0 cuya suma por celda es wₛ ≤ 1. Los precios restantes se integran sobre el producto entero de la celda, ya que son no negativos.')
p('Se retienen por separado d = 1 y cada d primo previo. Para los demás se agrupa por umbral y por T₇ nulo o positivo. En cada estrato, la ley condicional es independiente de k. En particular P(T₇=t | T₇&gt;0)=6/7ᵗ. Por ello los coeficientes de cada grupo son proporcionales al variar k antes del descuento y la normalización. Se suma la mezcla antes de maximizar la posición común.',9.8)
page('CAPAS','Cómo controlar todas las profundidades','El corte de las sumas viene acompañado de un mayorante de la cola infinita.')
h('12   Distribución recortada')
p('Aplicamos otra vez la comparación anidada, primero en un eje del producto conservado y después en el otro. Un prefijo de profundidad adicional u en el lado horizontal tiene medida como máximo mín(1−x,3⁻ᵘ). La diferencia de colas sucesivas da la masa de la capa. En el eje vertical se usa 5 y la fracción y. Las dos contribuciones se multiplican.')
eq(r'a(u)=\min(1-x,3^{-u})-\min(1-x,3^{-u-1}),\quad b(v)=\min(1-y,5^{-v})-\min(1-y,5^{-v-1}).',12.2)
p('Tenemos x ≤ 5/6 e y ≤ 7/10. En particular a(0) = máx(0,2/3−x), a(1) = 2/9−máx(0,x−2/3) y b(0) = 4/5−y. En las capas restantes usamos las diferencias de las potencias sin recorte. Usar la fórmula sin recorte cuando x &gt; 2/3 produciría una masa negativa.')
h('13   Maximización de posiciones sin perder los vínculos')
p('Fijemos un cofactor y una capa (u,v). Hay una unidad base, una rama, 1+u filas, 1+v columnas, 1+v bloques y D = (1+u)(1+v) celdas individuales. El coste local pₛ es una suma de bisagras con coeficientes no negativos, incluidos los pesos y las masas de capa. La convexidad se usa antes de redondear los valores de pₛ.')
p('La primera cota toma un representante uniforme en cada grupo y multiplica su vector por el tamaño del grupo. La esperanza restituye el vector original. Por convexidad, maximizar el coste de los representantes da una cota superior. Las marcas primarias de fila, columna y bloque se mantienen si salen elegidas. Sus ocho patrones tienen multiplicidades dadas por los productos de elecciones entre 1 y u, 1 y v, 1 y v, con divisor (1+u)(1+v)².')
p('La segunda cota mantiene las cuatro marcas primarias y la celda ℓ del 45n en todas las capas. Se aplica Jensen sólo a los grupos restantes de tamaños u, v, v y D−1. Fijados los representantes de los tres primeros, sea zₛ la carga anterior a las celdas individuales y Δₛ(t) el incremento de pₛ al añadir t unidades a zₛ. El coste es a lo sumo')
eq(r'\sum_s p_s(z_s)+\max\{\Delta_\ell(D),\ \Delta_\ell(1)+\max_s\Delta_s(D-1)\}.',14)
p('La primera alternativa corresponde a la coincidencia de ambas celdas. La segunda domina las elecciones distintas. Se suman las capas antes de maximizar en ℓ. Para cada cuádrupla se puede tomar el menor de los dos mayorantes.')
h('14   Cota de cola')
p('Sea Λ(u,v) = |G| + 12 + 4(1+u) + 8(1+v) + (1+u)(1+v), cota de la carga total. Se mayoran todas las masas de capa por las de x = y = 0 antes de sumar en las celdas. Si L es la suma de pendientes máximas, el corte u &lt; 12, v &lt; 9 exige añadir a lo sumo el siguiente primer momento. Se cuentan dos veces los términos en la intersección. Para la primera cola, por ejemplo, la suma de masas desde u = 12 es 3⁻¹² y la media condicional de u es 12 + 1/2. El lema tail12 prueba esta cota de momentos para cualquier rectángulo finito.',9.85)
eq(r'L\left[3^{-12}\Lambda(12+1/2,1/4)+5^{-9}\Lambda(1/2,9+1/4)\right].',14)
page('CERTIFICADO','De los vértices a la última desigualdad','Se fijan las observaciones antes de elegir pesos, y los pesos antes de recorrer los vértices.')
h('15   Interpolación y simetría')
p('Las distribuciones de presupuestos entre cinco filas, cuatro columnas y siete bloques forman un producto de símplices con 140 vértices. Tras fijar las posiciones r,c,t de 27,25,75, quedan presupuestos de 1/6, 1/20, 1/20. Los vértices de las distribuciones normalizadas son')
eq(r'(2e_r+e_{r\prime})/3,\qquad (4e_c+e_{c\prime})/5,\qquad (4e_t+e_{t\prime})/5.',13.5)
p('En el primer filtro, cada coordenada se descompone en una combinación convexa de vértices sin condicionar. El producto de los tres coeficientes tiene denominador común 75 = 3 · 5 · 5. Se multiplica por 75 tanto el coste como la reserva antes de comparar. En el segundo filtro se calculan los 140 vértices condicionados directamente. Las permutaciones que conservan G permiten elegir un representante para ξ₇, y las que además fijan ξ₇ permiten elegir v₀ = 28r + 7c + t.')
p('Con las marcas reales y ficticias fijadas, la expresión anidada anterior a las maximizaciones es afín por separado en cada distribución. Al observar 135, si coincide en fila con 27, su celda tiene x entre 2/3 y 5/6. En otro caso todas las x son a lo sumo 1/2. Ninguna celda atraviesa el punto de cambio de la fórmula. Interpolamos la expresión original y aplicamos las dos cotas de Jensen en los vértices. No se presupone convexidad de su mínimo.')
h('16   Proyección adicional y última rama')
p('Para una fila de precios con potencia inicial ya observada y razón geométrica 1/p, sean B el máximo general y Bᵢ el de la posición observada. El nuevo coste se acota por ((p−1)Bᵢ+B)/p. Se redondea hacia abajo el ahorro. Para 49 se usa p = 7 sobre la fila de potencias desde 49, cuyo peso total es 1/7. Se conserva también su descuento espacial cuando procede.')
p('La rama final tiene forma 2, ξ₇ = 207 y v₀ = 47. La rama de tres filas pierde su columna 0 y se borra la celda de fila 0, columna 0. Se numeran las 16 celdas activas desde cero por fila y columna. Sólo el índice 3 para 135 exige conocer 225. Sólo los índices 1, 11 y 14 de 225 exigen separar los 280 valores de ξ₄₉. En 58 casos se recalcula el descuento.')
table([['Separación','Casos','Máximo'],['Sólo 135','15','0,999997689'],['135 y 225','13','0,999997483'],['Con posición de 49','840','0,999999610']],[10,285,385])
p('En la peor comparación figuran (135,225,ξ₄₉) = (3,11,263) y su imagen simétrica (3,14,235), con vértice 15. La desigualdad exacta se lee directamente en leaves.csv.')
eq(r'10\,368\,279\,288\cdot120\,000 < 1\,244\,194\cdot10^9.',14)
page('AUDITORÍA','Qué comprueba cada verificador','La demostración escrita usa el cálculo externo. La formalización conserva una hipótesis explícita.')
h('17   Aritmética y exhaustividad')
p('El programa reduce.py vuelve a enumerar las seis formas y exige que las claves que necesitan subdivisión sean exactamente las declaradas. Calcula 1 900 ramas ordinarias y dos con proyecciones. La única clave que se retira antes de esa comparación es (29,2,207,47). El programa finish12.py recorre la subdivisión de la página 7. En cada caso usa un vector de pesos fijo para los 140 vértices. Todos los máximos son estrictamente inferiores a uno. Por los pasos 1–16 esto contradice una cobertura con hasta nueve primos.')
p('Los precios se calculan con fracciones y se redondean por exceso a escala 10⁹. Los pesos tienen denominador 1 000 y la reserva se mide en unidades de 1/120 000. Los costes locales y las capas se redondean por exceso. Una parada anticipada conserva una cota válida. El programa audit_prices12.py compara las 49 200 entradas con otro cálculo racional. Una segunda implementación de las capas reproduce los tres vértices críticos. El máximo global está en la forma 3, ξ₇ = 187, v₀ = 49, vértice 39. Se tiene 9 120 124 813 × 120 000 &lt; 1 094 415 × 10⁹.')
p('La carga es ≤ 140 y cada precio entero es ≤ 400 · 10⁹. Hay a lo sumo 20 celdas. El numerador de masa no supera 64 y las multiplicidades suman a lo sumo 12 · 9². El acumulador inicial más el término de redondeo está acotado por (20 · 64 · 400 · 10⁹ + 3¹² · 5⁹) · 12 · 9² &lt; 2⁶³. La suma acumulada de 90 filas y 108 capas queda por debajo de 2⁶³ incluso usando la cota de 22 sumandos por capa después de dividir. Se comprueban los límites antes de las multiplicaciones finales.')
h('18   Alcance de Lean')
p('Los módulos formales cubren la compresión, la pérdida por etapas, el descuento de 7, el reparto fraccionario, el recorte afín y la deducción de las tres reservas a partir de cajas reales. La exportación agrupa 2 019 filas de 140 pares coste–reserva. En las filas agrupadas se retiene una cota dominante en cada vértice. Lean comprueba las 282 660 desigualdades enteras con el kernel.')
panel('<b>Pendiente.</b> El teorema rank_ten_of_realization tiene como hipótesis CoversLayouts rows. Falta demostrar en Lean que todo arreglo de cajas se asocia a una de las filas y que las cifras dominan su coste y acotan por abajo la reserva en la escala elegida. La comprobación aritmética no certifica por sí sola este enlace.',10.1)
h('Antecedentes y materiales')
p(ref('M. Schroeder, Nine Prime Divisors in Odd Distinct Covering Systems','https://michaelschroeder.ai/research/NinePrimeSupport/companion')+' · '+ref('Dai, Li, Li y Yi, arXiv:2611.15110','https://arxiv.org/abs/2611.15110')+' · '+ref('Lasu Shin, trabajo sobre el factor 7','https://github.com/La5u/odd-covering-systems')+' · '+ref('IEadCa1, precios por celda y mezcla de topes','https://github.com/IEadCa1/erdos-7')+' · '+ref('P. Zeng, Hexagon 2612.10903v1','https://hexagonmath.org/2612.10903v1')+'. Los argumentos y el código trabajados con asistencia de OpenAI se ofrecen para revisión, sin atribuir prioridad.',9.35)
end()
c.save()
out=fitz.open('base.pdf')
for i,where,d in eqs:out[i].show_pdf_page(where,d,0)
out.save('Erdos7_rango10.pdf',garbage=4,deflate=True)
for n,pag in enumerate(out):pag.get_pixmap(matrix=fitz.Matrix(1.0,1.0)).save('check%d.png'%(n+1))

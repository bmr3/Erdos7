# Una cota por perfiles para coberturas impares

## Enunciado y alcance

Sea $Q$ el mínimo común múltiplo de los módulos de una familia finita que cubre los enteros con clases de congruencia de módulos impares, mayores que uno y distintos dos a dos. La meta es $\omega(Q)\ge10$. El proyecto conserva los exponentes arbitrarios de los módulos en la conclusión.

La revisión 15 demuestra en Lean una cota superior para cada coste de vértice. El [enunciado de vertex_full](../logs/Certificate15.log) muestra las condiciones geométricas que necesita y el argumento adicional que aún aparece en el teorema de rango. Falta demostrar que los costes se pueden pagar. Incluso un cierre de esta meta dejaría abierta la cuestión original sobre sumas de un entero libre de cuadrados y una potencia de dos.

## De las asignaciones a los cofactores

La [reducción anterior](Vertices14.md) deja una tabla de $1\,976\,831\,999$ vectores de profundidad distintos. Cada uno tiene una posición en $\mathbb Z/9\mathbb Z\times\mathbb Z/5\mathbb Z$. La nueva cota evita enumerar las asignaciones de estas posiciones.

1. [Tracking15.lean](../Lean/Tracking15.lean) elige un representante por cada vector de exponentes de los primos de 7 a 29. La inyectividad de los nueve exponentes distingue anclas que comparten cofactor.
2. [Entries15.lean](../Lean/Entries15.lean) contabiliza las posiciones aceptadas al recorrer las coordenadas. Las que quedan vacías tienen carga de base uno y aportación cero a los umbrales pertinentes.
3. [Tariff15.lean](../Lean/Tariff15.lean) y [Profiles15.lean](../Lean/Profiles15.lean) separan los funcionales lineales positivos de las cargas en cada celda. Se evalúan en $f_x(j)=\max(x-j,0)$.
4. [CompactRate15.lean](../Lean/CompactRate15.lean) y [TailPrice15.lean](../Lean/TailPrice15.lean) dan la cota tras ampliar las alturas internas. El producto de posiciones se trunca en 16 porque ningún umbral supera 16. La masa restante se conserva en ese último estado.
5. [Strata15.lean](../Lean/Strata15.lean) separa la primera ley en el nivel cero y el nivel positivo de 7. Solo el primero recibe el descuento dependiente de las dos marcas observadas.

## Los 39 perfiles de continuación

Al fijar un último primo $p>7$ con exponente $e>0$, el precio del cofactor se obtiene del que tiene ese exponente igual a uno multiplicando por $p^{1-e}$. [LastTag15.lean](../Lean/LastTag15.lean) prueba la identidad. [Fiber15.lean](../Lean/Fiber15.lean) acota la suma en cada grupo por $p/(p-1)$, aun si faltan exponentes.

Si la suma de los exponentes anteriores es cero o uno, quedan seis etiquetas con un solo primo y $1+2+3+4+5+6=21$ con otro primo anterior elevado a uno. [LightTags15.lean](../Lean/LightTags15.lean) comprueba el recuento.

Si esa suma es al menos dos, al alcanzar el último primo se dispone de al menos tres posiciones. La interpolación solo necesita los índices de 1 a $\lceil16/3\rceil=6$. [Six15.lean](../Lean/Six15.lean) prueba la restricción y [Expand15.lean](../Lean/Expand15.lean) reconstruye el funcional mediante sus valores en los seis indicadores. Hay dos estados de 7, por lo que se suman doce perfiles residuales. Los vectores sin primo posterior a 7 aportan cero en esta etapa.

[Basis15.lean](../Lean/Basis15.lean) obtiene una identidad para todo vector $v$, regla $W$, celda $z$ y función $f$.

$$
 T_v(W,z;f)=\sum_{r=1}^{39} w_{vr} U_r(W,z;f),\qquad w_{vr}\ge0 .
$$

Los pesos no dependen de la celda, la regla, la capa ni el vértice. Esa independencia permite reagrupar antes de maximizar. [Masses15.lean](../Lean/Masses15.lean) normaliza sin dividir indebidamente por una masa nula.

## Suma de los pesos residuales

La caja inicial de siete exponentes tiene $5\,990\,400$ vectores. [EnumPos15.lean](../Lean/EnumPos15.lean) permite ampliarla al intervalo de 0 a 12 en cada eje. [Dynamic15.lean](../Lean/Dynamic15.lean) transforma la suma sobre palabras en una recurrencia cuyo estado es el producto truncado $1\le m\le16$ y la suma truncada $s\in\{0,1,2\}$ de exponentes anteriores.

[Whole15.lean](../Lean/Whole15.lean) extiende las sumas geométricas y separa los exponentes cero, uno y al menos dos. Para el último grupo y un nivel $j$, hay $j-1$ exponentes aceptados cuando $j\ge2$. Si $c$ es el parámetro de la ley del eje, la masa total de este grupo es $c/(p-1)-c/p$. Se resta la masa ya contada para $j<\lfloor15/m\rfloor$ y el resto se evalúa en el estado 16. [Completed15.lean](../Lean/Completed15.lean) comprueba la desigualdad para toda la recurrencia y produce constantes independientes de las alturas.

## De los perfiles a los vértices

Las dos filas adicionales del cálculo externo tratan las potencias de 7. En [PrimePeaks15.lean](../Lean/PrimePeaks15.lean) se conserva una tarifa común. Sus pesos son $6/7$ para 7, $6/49$ para 49 y $1/49$ para el máximo que cubre las demás potencias. Así se recupera la organización de $2+39=41$ filas del cálculo externo.

La [nota espacial](Espacial15.md) detalla las dos cotas convexas, el recorte de capas y las simetrías. [Grouped15.lean](../Lean/Grouped15.lean) justifica usar un máximo independiente por perfil. Para las dos potencias observadas se conservan los mismos códigos en los 140 vértices. No se ha intercambiado un máximo con una suma como si fueran iguales.

[Certificate15.lean](../Lean/Certificate15.lean) demuestra la implicación hacia `Direct14`. [Join15.lean](../Lean/Join15.lean) también establece `Vertices14 → Direct14` usando la escala de las filas tempranas y la reserva exacta de las filas condicionadas.

## Qué falta verificar

[Primary15.lean](../Lean/Primary15.lean) permite empezar por $6\cdot140\cdot280=235\,200$ claves antes de aplicar simetrías. Una clave fija la forma, el vértice inicial y las marcas del cofactor 7. Si se satisface `Prior15`, una regla sin descuento por 49 y sin cortes cubre simultáneamente todas las marcas de 49 y todos los cortes para esa clave. Para las restantes se puede usar `Paid15` con los datos adicionales. El recuento de claves describe el dominio y no certifica que se hayan pagado.

En cada caso hace falta una regla común a los 140 vértices. Si $R_k$ son sus fondos y $B_k$ la cota espacial, hay que justificar

$$
R_k\ge20/3,\qquad B_k\le\frac{49\,999\,999}{50\,000\,000}R_k
\quad(0\le k<140).
$$

El proyecto ya verifica las comparaciones entre las cantidades almacenadas en las tablas. Queda relacionar los máximos espaciales de cada caso con esas cantidades o demostrar directamente las dos desigualdades. La igualdad entre coeficientes de precio no cubre esa obligación.

## Controles externos

Desde la raíz del repositorio se puede ejecutar

```sh
bash exact/compile.sh
python3 exact/profiles15.py
```

[profiles15.py](../exact/profiles15.py) calcula las tarifas con fracciones y la recurrencia de tres estados. Recupera los coeficientes de las tablas de [verified_prices.py](../exact/verified_prices.py) tomando segundas diferencias. [El registro](../logs/profiles15.log) confirma los 3 936 coeficientes redondeados, los 49 200 valores y las tres sumas de pendientes. El control cubre el perfil que termina en 29 y los tres parámetros. No pasa a formar parte de la base de confianza de Lean.

Como exploración independiente, [OrdersTest15.lean](../Lean/OrdersTest15.lean) estudia las contribuciones marginales de distintos órdenes. Con SciPy instalado y después de compilar la carpeta `exact`, `python3 experiments/orders15.py exact` prueba una mezcla en una sola configuración. El programa usa programación lineal para proponer pesos y vuelve a calcular la cota con enteros y fracciones. Este experimento no se usa en la demostración por perfiles.
